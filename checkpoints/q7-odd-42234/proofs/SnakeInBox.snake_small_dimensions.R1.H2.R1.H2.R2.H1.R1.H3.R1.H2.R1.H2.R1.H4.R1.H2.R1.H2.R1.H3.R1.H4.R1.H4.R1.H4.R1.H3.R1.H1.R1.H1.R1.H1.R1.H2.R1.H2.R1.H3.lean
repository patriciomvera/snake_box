import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856716849) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3506535) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969645944864) (lf 138553901154406) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 12765570287955625001034)) (node (node (lf 385055) (lf 141304359002337) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 15033171973) (lf 128104447402149) (lf 128104447402149)) (lf 8486430125394151096454) (lf 123710025162911)) (node (node (lf 10256777027746147745798) (lf 3195163) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 990906280989769924) (lf 15369535652)) (node (node (lf 6241624093) (lf 3195205) (lf 6241624093) (lf 6241624093)) (node (lf 12416622745) (lf 117660227125306) (lf 12416622745) (lf 12416622745)) (lf 1531270608053633044) (lf 9150634525732254580904))) (node (node (node (lf 1597603) (lf 203416228479026) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 3539313) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 51133398294557)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 53332555735073)) (node (node (lf 31338296188951) (lf 3162407) (lf 31338296188951) (lf 31338296188951)) (node (lf 1080961229026328720) (lf 16912449553) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16040730831) (lf 130857454854310)) (node (node (lf 4228128799) (lf 3260747) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 128656283091016) (lf 34638576050203) (lf 34638576050203)) (lf 12617996332616565440534) (lf 7584178221))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (lf 125908377182403) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 14362001415) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443753096) (lf 141302345474257)) (node (node (lf 6789122479188201341064) (lf 3457327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 136349643374616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 101553901283135817486237712) (lf 62129454227529)) (node (node (lf 12819095703) (lf 3539285) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 123159664394326) (lf 4094074925) (lf 4094074925)) (lf 136903762043093) (lf 62129856929871))) (node (node (node (lf 237573) (lf 17249050813) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 10200743941) (lf 1384489) (lf 1384489)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 99516071190675) (lf 3195157) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 16912449543) (lf 1433647) (lf 1433647)) (lf 1053962173398212802) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 12349390998) (lf 17047027752) (lf 12349390998) (lf 12349390998)) (lf 6107603027) (lf 136904835915977)) (node (node (lf 123705863938201) (lf 3408225) (lf 123705863938201) (lf 123705863938201)) (node (lf 1135011022027194524) (lf 125359358771296) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 136904298930329) (lf 140203907735759)))) (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (node (lf 4765294659) (lf 138554169589866) (lf 4765294659) (lf 4765294659)) (lf 12765570287405265141786)) (node (node (lf 1302673) (lf 141304224751857) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 15435874309) (lf 101716168335497) (lf 101716168335497)) (lf 1646665) (lf 140202699612375)) (node (node (lf 10671562903) (lf 3522845) (lf 10671562903) (lf 10671562903)) (node (lf 3288719401) (lf 15033171985) (lf 3288719401) (lf 3288719401)) (lf 6376005711) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3211591) (lf 12684861595) (lf 12684861595)) (node (lf 16711622809) (lf 126456320278586) (lf 16711622809) (lf 16711622809)) (lf 121510599237781) (lf 7449960547))) (node (node (node (lf 172037) (lf 25233924152) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 3473779) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021443) (lf 68725987057749)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 10330428896601853558792) (lf 3375401) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187603) (lf 92369177608216) (lf 3557187603) (lf 3557187603)) (lf 14966972615) (lf 1908841)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455803985946) (lf 17047289928) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12617996332616565440534) (lf 8389484621))) (node (node (node (lf 1122313) (lf 2072763) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 3441021) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377247941) (lf 139103053766861)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 368683) (lf 15033171975) (lf 368683) (lf 368683)) (lf 58829979639883) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576584) (lf 3244337) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 102265856147496) (lf 103915996881045) (lf 103915996881045)) (lf 123709085573321) (lf 57731139051561)) (node (node (lf 1318945) (lf 3473751) (lf 1318945) (lf 1318945)) (node (lf 8389107741) (lf 131955757547606) (lf 8389107741) (lf 8389107741)) (lf 123709622509721) (lf 61030076833871))) (node (node (node (lf 630813) (lf 17249067231) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 12080021509) (lf 57727649128487) (lf 57727649128487)) (lf 98531217821735768159698950) (lf 53332690034719)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 10200743953) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 6778806341)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639465) (lf 117659824472116) (lf 3825639465) (lf 3825639465)) (lf 5839151171) (lf 132506789388489)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 1432179320012783646) (lf 136354475212896) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 9150562459341049888920) (lf 131407411994799)))) (node (node (node (node (lf 1204357) (lf 1153054011731804336) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3309935) (lf 55528357437477) (lf 55528357437477)) (node (lf 5570617411) (lf 17047617648) (lf 5570617411) (lf 5570617411)) (lf 999920078253801626)) (node (node (lf 1433735) (lf 1157564759124410608) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 57729796874309) (lf 8265145767599913156766)) (node (node (lf 118208171532435) (lf 3211553) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 15435874321) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 13208337187768711561254)) (node (node (lf 14832378013) (lf 3408201) (lf 14832378013) (lf 14832378013)) (node (lf 136901614182553) (lf 138550948364346) (lf 136901614182553) (lf 136901614182553)) (lf 990910679573102740) (lf 7181459499))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 3375481) (lf 125906229502117) (lf 125906229502117)) (lf 97926090784102505085681668) (lf 68725718556749)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 96218878664867) (lf 12080021511) (lf 96218878664867) (lf 96218878664867)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 101715094462613) (lf 3506473) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 116558433779736) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 57731273498665)) (node (node (lf 86441664369572614550798358) (lf 3293521) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094124085) (lf 125358553464916) (lf 4094124085) (lf 4094124085)) (lf 122609976533143) (lf 7584129069))) (node (node (node (lf 79791760605864921497911300) (lf 1925339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435815) (lf 3383707) (lf 11745435815) (lf 11745435815)) (lf 8412670172896167501956) (lf 123709890928797)) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 368677) (lf 15435874311) (lf 368677) (lf 368677)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 50029859659795) (lf 3391797) (lf 50029859659795) (lf 50029859659795)) (node (lf 103366241058964) (lf 119858042454056) (lf 103366241058964) (lf 103366241058964)) (lf 132505178579145) (lf 66527500509225)) (node (node (lf 6509830175) (lf 3391835) (lf 6509830175) (lf 6509830175)) (node (lf 103916399665309) (lf 123159932829786) (lf 103916399665309) (lf 103916399665309)) (lf 123709622493385) (lf 13503516619794991923246))) (node (node (node (lf 1679505) (lf 141304358756543) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 13422362629) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118211393167559) (lf 52232909938719)) (node (node (lf 117110136348821) (lf 3326231) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 12080021521) (lf 7449600047) (lf 7449600047)) (lf 630853) (lf 7047258149)) (node (node (lf 2214830107) (lf 3440961) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 126455917625396) (lf 66524279119913) (lf 66524279119913)) (lf 102157552558725185994768402) (lf 128108474212521)) (node (node (lf 6644080675) (lf 3424613) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 128658162139236) (lf 17114325167) (lf 17114325167)) (lf 52233044189267) (lf 9372026984762366017742)))) (node (node (node (node (lf 1335431) (lf 1153054011328954544) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3441009) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277955) (lf 68725987057755)) (node (node (lf 1695919) (lf 1157563659344281824) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532526851584983048) (lf 1843297)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 16107044881) (lf 132503030849709) (lf 132503030849709)) (lf 100949364644900102929465414) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3539273) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064487963) (lf 119860189937736) (lf 33539064487963) (lf 33539064487963)) (lf 990910679573102740) (lf 130857655943338))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3473785) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111478853827) (lf 105181121517887267174711324)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 13422362631) (lf 129204361715875) (lf 129204361715875)) (lf 7969930299079227113608) (lf 141302345490641)) (node (node (lf 119307280507017) (lf 3244331) (lf 119307280507017) (lf 119307280507017)) (node (lf 93089501971846011145191444) (lf 125354526933016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53331750395977) (lf 66527500755017)) (node (node (lf 14966595743) (lf 3391829) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (lf 999917878962077846) (lf 8389435437))) (node (node (node (lf 7379454313395251101828) (lf 2072701) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 139269) (lf 127005338427555) (lf 127005338427555)) (lf 47834058006599) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 16107044871) (lf 11879686309) (lf 11879686309)) (lf 981897982156300482) (lf 7181492323)) (node (node (lf 10404368998033204142098) (lf 3522869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416508055) (lf 128654135607336) (lf 12416508055) (lf 12416508055)) (lf 8855378520966094717072) (lf 128108608659625)) (node (node (lf 6509830169) (lf 3342685) (lf 6509830169) (lf 6509830169)) (node (lf 851282596235411612) (lf 131956025983066) (lf 851282596235411612) (lf 851282596235411612)) (lf 119311307448473) (lf 132507192090799))) (node (node (node (lf 918828892453732484) (lf 140203773386943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 14362001413) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486173379) (lf 140202833862875)) (node (node (lf 1237015) (lf 3473689) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 13422362641) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (node (lf 8120639513) (lf 138550545711156) (lf 8120639513) (lf 8120639513)) (lf 46734814781461) (lf 136904835670185)) (node (node (lf 3422904355) (lf 3359079) (lf 3422904355) (lf 3422904355)) (node (lf 4228259873) (lf 17047519332) (lf 4228259873) (lf 4228259873)) (lf 51133398278171) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 286725) (lf 7584161841) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (node (lf 1441185969377509408) (lf 17047535718) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 12765570287955625000986)) (node (node (lf 647199) (lf 141304358969585) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 15033475168) (lf 101716705222823) (lf 101716705222823)) (lf 8486466154191170060422) (lf 140202833862863)) (node (node (lf 10256777031044682629126) (lf 3244315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 1695823) (lf 127558718357668)) (node (node (lf 85837127663781805736280084) (lf 3227973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 119859250413626) (lf 16711622837) (lf 16711622837)) (lf 12544200348022960848916) (lf 9150666052579047833768))) (node (node (node (lf 873787397950718084) (lf 2039929) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 3359091) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692867) (lf 68725718605901)) (node (node (lf 401425) (lf 3227907) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 128106595147973) (lf 1585320401457348688)) (node (node (lf 18143619751945) (lf 3211559) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026295952) (lf 16912621692) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 13893198023) (lf 127558852591782)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 131954818023496) (lf 32439015923739) (lf 32439015923739)) (lf 1540282755446358038) (lf 8389484645))) (node (node (node (lf 1237127) (lf 2089213) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 3375485) (lf 56628003282983) (lf 56628003282983)) (lf 117111747322053) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3326217) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 14362402902) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 141302345441489)) (node (node (lf 7969714099905612644488) (lf 3522863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 138548666662936) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 101553901350691461298487312) (lf 62129454227497)) (node (node (lf 14966579351) (lf 3359063) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 125358687682646) (lf 4094074909) (lf 4094074909)) (lf 119311441764505) (lf 62129856929839))) (node (node (node (lf 368645) (lf 141304224522429) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 10201636888) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 1826911)) (node (node (lf 117108257235091) (lf 3227925) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 16912539772) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 106993846205060452603936802)) (node (node (lf 102815008776339) (lf 3440955) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954029718) (lf 102266661453876) (lf 104465954029718) (lf 104465954029718)) (lf 5704933443) (lf 136904835915945)) (node (node (lf 725166411895472272) (lf 3440993) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (lf 136903761928345) (lf 140203907735727)))) (node (node (node (node (lf 548883) (lf 132507192074417) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3342701) (lf 55528088969251) (lf 55528088969251)) (node (lf 5033730115) (lf 17047568490) (lf 5033730115) (lf 5033730115)) (lf 14967087323)) (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 15436128358) (lf 128105521160359) (lf 128105521160359)) (lf 44535120453701) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3408159) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 15033573472) (lf 62125695688745) (lf 62125695688745)) (lf 7449747535) (lf 13208364209916567371846)) (node (node (lf 14832345243) (lf 3260743) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 128655343566906) (lf 101716973658265) (lf 101716973658265)) (lf 119311307415701) (lf 7449960523))) (node (node (node (lf 303109) (lf 206716307046456) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3506547) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 53332555767837)) (node (node (lf 1450129) (lf 3293443) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 119310502125705) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3408169) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 98966247473176) (lf 3959840803) (lf 3959840803)) (lf 16040714439) (lf 62129454243941)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (node (lf 11584825526706189451290) (lf 117661971955796) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122610110881991) (lf 8389484589))) (node (node (node (lf 40134926082057) (lf 2089195) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3473789) (lf 96218610196643) (lf 96218610196643)) (lf 7822338331541218279556) (lf 139103053766813)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 15033491552) (lf 3288703013) (lf 3288703013)) (lf 58829979607107) (lf 9445746397716005126304)) (node (node (lf 7969822190145161560200) (lf 3309873) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442524836) (lf 109962437656616) (lf 103366442524836) (lf 103366442524836)) (lf 132505178595529) (lf 66528037642313)) (node (node (lf 2214846493) (lf 3490135) (lf 2214846493) (lf 2214846493)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (lf 136903762043081) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 17249067199) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 12080685108) (lf 26940786647049) (lf 26940786647049)) (lf 113812943986883) (lf 53332690001999)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 10201735192) (lf 4228243499) (lf 4228243499)) (lf 6241787981) (lf 6778806309)) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639449) (lf 119858847760436) (lf 3825639449) (lf 3825639449)) (lf 5839151123) (lf 132506789388457)) (node (node (lf 2617548835) (lf 3539297) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 138553498501216) (lf 12819325103) (lf 12819325103)) (lf 9150593986187843141784) (lf 140203773485231)))) (node (node (node (node (lf 1335429) (lf 1085498367650955440) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3342703) (lf 55528894308389) (lf 55528894308389)) (node (lf 6644359235) (lf 138555109113976) (lf 6644359235) (lf 6644359235)) (lf 1810525)) (node (node (lf 1695879) (lf 1157564759124410592) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 16107217008) (lf 128104447385737) (lf 128104447385737)) (lf 44535120437257) (lf 9371954918371161129118)) (node (node (lf 14429642899) (lf 3277089) (lf 14429642899) (lf 14429642899)) (node (lf 7583703085) (lf 15436226662) (lf 7583703085) (lf 7583703085)) (lf 6375989319) (lf 13208364209916567142438)) (node (node (lf 12684861589) (lf 3424585) (lf 12684861589) (lf 12684861589)) (node (lf 1116994424494424216) (lf 17047175226) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 120960776315028) (lf 7181262891))) (node (node (node (lf 1351813) (lf 141303956054201) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 3408249) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681079912863791333380) (lf 68725718556701)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 12080701492) (lf 102815948431523) (lf 102815948431523)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 119307280507029) (lf 3522857) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834789) (lf 117657945423896) (lf 33538661834789) (lf 33538661834789)) (lf 53331750412361) (lf 66528037642343)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (node (lf 4094124077) (lf 126458065109076) (lf 4094124077) (lf 4094124077)) (lf 122060287959238) (lf 8389533773))) (node (node (node (lf 110512261243017) (lf 1925307) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 57349) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 139103322218701)) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 499757) (lf 15436144742) (lf 499757) (lf 499757)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 50031738740763) (lf 3424565) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 123156577386536) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353741) (lf 132506789404901)) (node (node (lf 2214830105) (lf 3440987) (lf 2214830105) (lf 2214830105)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (lf 136904298930389) (lf 132507192090855))) (node (node (node (lf 1417373) (lf 17114718431) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 13422862408) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 127007486189767) (lf 12913153249393756454942)) (node (node (lf 6641530511650192507012) (lf 3375385) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 12080783412) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 761933) (lf 57731139018789)) (node (node (lf 1946378261) (lf 3473729) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 128654940913716) (lf 66524279119897) (lf 66524279119897)) (lf 1744981) (lf 136905372803273)) (node (node (lf 2886000675) (lf 3457381) (lf 2886000675) (lf 2886000675)) (node (lf 17114325151) (lf 131956697071716) (lf 17114325151) (lf 17114325151)) (lf 52233044189259) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597575) (lf 811091) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 3457393) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13624713411) (lf 53332555816989)) (node (node (lf 927837191354318982) (lf 3162371) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101532530700077023240) (lf 53332690051153)) (node (node (lf 18143619768341) (lf 3195173) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 16107315312) (lf 132503030849705) (lf 132503030849705)) (lf 14027448523) (lf 128108608413863)) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (node (lf 33539064422427) (lf 123158724870216) (lf 33539064422427) (lf 33539064422427)) (lf 1761367) (lf 7584178277))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 3506553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125907571876035) (lf 123709890978005)) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560226109437932765320) (lf 141302345490593)) (node (node (lf 119307817394325) (lf 3260715) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782372) (lf 126454038577176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62128917192781) (lf 66527500754985)) (node (node (lf 10671579287) (lf 3424597) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (lf 122060220711062) (lf 13429734147099646853164))) (node (node (node (lf 237585) (lf 8389369917) (lf 237585) (lf 237585)) (node (lf 15503515811) (lf 1187845) (lf 15503515811) (lf 15503515811)) (lf 56630151028807) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 16107233392) (lf 12685025453) (lf 12685025453)) (lf 1053955576194228418) (lf 6913024067)) (node (node (lf 87421711769747) (lf 3178809) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819161239) (lf 131952670539816) (lf 12819161239) (lf 12819161239)) (lf 8855446076609906966672) (lf 136905372803303)) (node (node (lf 87046200935750735069642768) (lf 3162463) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1135011022429913260) (lf 136354072559706) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 136903762026649) (lf 140203907735783))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 14362386518) (lf 97318121824421) (lf 97318121824421)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 3490073) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 13422960712) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 15571132612)) (node (node (lf 6241394717) (lf 3457347) (lf 6241394717) (lf 6241394717)) (node (lf 66524279021593) (lf 17047126068) (lf 66524279021593) (lf 66524279021593)) (lf 51132995510293) (lf 9150666052579048063176)) (node (node (lf 6644129827) (lf 3408231) (lf 6644129827) (lf 6644129827)) (node (lf 4094042145) (lf 128658296356966) (lf 4094042145) (lf 4094042145)) (lf 51133398212635) (lf 1974385))))) (node (node (node (node (node (lf 548869) (lf 7583965233) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 3391851) (lf 93469629776035) (lf 93469629776035)) (node (lf 1441184869865881632) (lf 131957099724906) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 12765570287955624935450)) (node (node (lf 647215) (lf 141304358969569) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 15301640197) (lf 97318121824393) (lf 97318121824393)) (lf 8486466157489772093574) (lf 140202833862815)) (node (node (lf 10268893331) (lf 3277083) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 14630469649) (lf 16040583343) (lf 16040583343)) (lf 5436465227) (lf 1892455)) (node (node (lf 10805813403) (lf 3342661) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 123157785346106) (lf 12416524441) (lf 12416524441)) (lf 1531274456545656852) (lf 9150666052578913616040))) (node (node (node (lf 1089541) (lf 25233924200) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 3391859) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715075) (lf 68725718605853)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (node (lf 25841543503907) (lf 1105937) (lf 25841543503907) (lf 25841543503907)) (lf 110514274869385) (lf 12986944728738600452128)) (node (node (lf 84626873552489231146975240) (lf 3227943) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 2080785) (lf 3959857203) (lf 3959857203)) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3359055) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051498) (lf 136352864600136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1540278906820018198) (lf 7181475917))) (node (node (node (lf 1368199) (lf 2072811) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 3391869) (lf 56628003266595) (lf 56628003266595)) (lf 125907840344261) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 14630469639) (lf 3288703019) (lf 3288703019)) (lf 58829979623499) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 17046896664) (lf 103916265447589) (lf 103916265447589)) (lf 114912858317001) (lf 66527500738633)) (node (node (lf 14966841503) (lf 3408215) (lf 14966841503) (lf 14966841503)) (node (lf 8389107765) (lf 126458199326806) (lf 8389107765) (lf 8389107765)) (lf 123709622509769) (lf 62129856897103))) (node (node (node (lf 630789) (lf 140754468700348) (lf 630789) (lf 630789)) (node (lf 22542605918217) (lf 11274616837) (lf 22542605918217) (lf 22542605918217)) (lf 98530627489893313900199942) (lf 53332690034775)) (node (node (lf 99516339626131) (lf 3277077) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 2080775) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 1876069)) (node (node (lf 120407194820755) (lf 3522875) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752044182) (lf 109963242962996) (lf 12752044182) (lf 12752044182)) (lf 5704933395) (lf 128108608430249)) (node (node (lf 1008894837821505680) (lf 3473761) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4228341807) (lf 128657893703776) (lf 4228341807) (lf 4228341807)) (lf 8265118743802991411352) (lf 140203773485287)))) (node (node (node (node (lf 548899) (lf 141303419363537) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3162479) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 136355548954736) (lf 5570601027) (lf 5570601027)) (lf 14967070923)) (node (node (lf 1695889) (lf 141304224686305) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 15704342533) (lf 128104447402121) (lf 128104447402121)) (lf 40136939708425) (lf 140202699579599)) (node (node (lf 14429659287) (lf 3522847) (lf 14429659287) (lf 14429659287)) (node (lf 7583703087) (lf 15301640209) (lf 7583703087) (lf 7583703087)) (lf 5302214727) (lf 13208364209916567371814)) (node (node (lf 10805813397) (lf 3342663) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 131953878499386) (lf 136901614280873) (lf 136901614280873)) (lf 121510330671253) (lf 7449960491))) (node (node (node (lf 565253) (lf 206716307046456) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 3539315) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 68725987057741)) (node (node (lf 1712273) (lf 3326211) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 11274616839) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128106595147913) (lf 1585320401323032608)) (node (node (lf 10330428900450345582600) (lf 3424553) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 102264782405656) (lf 3959840787) (lf 3959840787)) (lf 16040845519) (lf 66527500755045)) (node (node (lf 6375596055) (lf 3244369) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 119860995244116) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881943) (lf 8389533797))) (node (node (node (lf 79790579942186610048679940) (lf 2089179) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 3506557) (lf 11342766243) (lf 11342766243)) (lf 8412634141899923931268) (lf 123709890928845)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 401453) (lf 15301640199) (lf 401453) (lf 401453)) (lf 12175256455500821782594) (lf 9445746397715736690848)) (node (node (lf 1269787) (lf 3227955) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 116559507521576) (lf 103366442524820) (lf 103366442524820)) (lf 132506252353743) (lf 66528037642281)) (node (node (lf 2214846489) (lf 3539287) (lf 2214846489) (lf 2214846489)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (lf 119311441666201) (lf 13503521126143666798638))) (node (node (node (lf 1286289) (lf 141304358887647) (lf 1286289) (lf 1286289)) (node (lf 57727649128485) (lf 12482723845) (lf 57727649128485) (lf 57727649128485)) (lf 118210990497987) (lf 53332690001951)) (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 11274616849) (lf 4228243495) (lf 4228243495)) (lf 663629) (lf 55531981545509)) (node (node (lf 981886983818403986) (lf 3375425) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639541) (lf 123157382692916) (lf 8120639541) (lf 8120639541)) (lf 6107586627) (lf 136904835899593)) (node (node (lf 2885984291) (lf 3309923) (lf 2885984291) (lf 2885984291)) (node (lf 12819325087) (lf 17047486560) (lf 12819325087) (lf 12819325087)) (lf 9150593986187708924056) (lf 140203773452495)))) (node (node (node (node (lf 1597573) (lf 1153054011731607728) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3375473) (lf 55528894341157) (lf 55528894341157)) (node (lf 6644392003) (lf 17047683192) (lf 6644392003) (lf 6644392003)) (lf 53332555817045)) (node (node (lf 1433759) (lf 1157564759124345056) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 16643981317) (lf 101716705222793) (lf 101716705222793)) (lf 12101532530700077023300) (lf 9371954918370892693662)) (node (node (lf 14429708439) (lf 3359011) (lf 14429708439) (lf 14429708439)) (node (lf 7583703081) (lf 15704342545) (lf 7583703081) (lf 7583703081)) (lf 7449731143) (lf 13208364209366475784230)) (node (node (lf 14832345237) (lf 3457353) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (lf 118761551593620) (lf 61030076801099))) (node (node (node (lf 1613957) (lf 136904835801273) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 3424633) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681115943859833552900) (lf 105180088500219139439820828)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 12482723847) (lf 129204227498147) (lf 129204227498147)) (lf 128106595131529) (lf 123710025179345)) (node (node (lf 101715631349911) (lf 3162411) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661834773) (lf 119856968712216) (lf 33538661834773) (lf 33538661834773)) (lf 62127843434569) (lf 62129454243913)) (node (node (lf 10805829783) (lf 3162451) (lf 10805829783) (lf 10805829783)) (node (lf 4094124061) (lf 128657088397396) (lf 4094124061) (lf 4094124061)) (lf 122060287959190) (lf 8389533741))) (node (node (node (lf 6198790635083801870468) (lf 1794235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 1105925) (lf 15503532199) (lf 15503532199)) (lf 47833655337027) (lf 139103322218653)) (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 15704342535) (lf 11879686315) (lf 11879686315)) (lf 120410282221763) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3473717) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819308711) (lf 125355600674856) (lf 12819308711) (lf 12819308711)) (lf 132506252353737) (lf 136904835916005)) (node (node (lf 53328528777241) (lf 3178845) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 126458467762266) (lf 139100905971885) (lf 139100905971885)) (lf 123709622493337) (lf 140203907735787))) (node (node (node (lf 1679517) (lf 17114718399) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 14227767301) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023060679) (lf 123710025195735)) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 6778560549)) (node (node (lf 6241361947) (lf 3506497) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 131953475846196) (lf 3825541145) (lf 3825541145)) (lf 51132995625029) (lf 136905372803241)) (node (node (lf 3422871587) (lf 3506533) (lf 3422871587) (lf 3422871587)) (node (lf 1144019321196232862) (lf 136354743648356) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 52233044189211) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335443) (lf 811059) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 3482023) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 13624729795) (lf 51133398294605)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 2080773) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532530700077006856) (lf 53332690051105)) (node (node (lf 13745439023113) (lf 3227941) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 16643981329) (lf 132503030833321) (lf 132503030833321)) (lf 14027448519) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3195211) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115755) (lf 125357748158536) (lf 34638576115755) (lf 34638576115755)) (lf 52232641372183) (lf 8389533803))) (node (node (node (lf 319495) (lf 136904768684216) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262138234951729288) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782356) (lf 128653061865496) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62128917192777) (lf 57731273269289)) (node (node (lf 12819095707) (lf 3473749) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860085) (lf 17047388244) (lf 68723570860085) (lf 68723570860085)) (lf 123709622509781) (lf 1957999))) (node (node (node (lf 368657) (lf 208915598639164) (lf 368657) (lf 368657)) (node (lf 15503581351) (lf 1089553) (lf 15503581351) (lf 15503581351)) (lf 56630687899719) (lf 9298167940976811278492)) (node (node (lf 83418980840616371454885892) (lf 3490067) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 16643981319) (lf 12684992677) (lf 12684992677)) (lf 1053962173398221003) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3211577) (lf 102815008792731) (lf 102815008792731)) (node (lf 12752191654) (lf 136350717116456) (lf 12752191654) (lf 12752191654)) (lf 8855446076609772716176) (lf 132506789404873)) (node (node (lf 123705863954589) (lf 3318163) (lf 123705863954589) (lf 123705863954589)) (node (lf 1135011022429913244) (lf 138553095848026) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 136904298930377) (lf 132507192058063))) (node (node (node (lf 385041) (lf 141304359002361) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 14630469637) (lf 101716168335525) (lf 101716168335525)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 47830836387863) (lf 3522841) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 14227767313) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 15571132580)) (node (node (lf 4093878293) (lf 3490115) (lf 4093878293) (lf 4093878293)) (node (lf 11511308765289616048152) (lf 109963645616186) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1531274456545771588) (lf 9150666052579048063144)) (node (node (lf 87650737709102135901454371) (lf 3424615) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1441185969646010416) (lf 131956831289446) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 52232909905947) (lf 7584211025))))) (node (node (node (node (node (lf 286727) (lf 13577312605488242360368) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 136355146301546) (lf 1597507) (lf 1597507)) (lf 12765561280206010400794)) (node (node (lf 9961593105864873607174) (lf 141304358904033) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 15301910628) (lf 128104984289447) (lf 128104984289447)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 3375389) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 5436465223) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3162439) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 125356808634426) (lf 16711622825) (lf 16711622825)) (lf 121510599237829) (lf 1925227))) (node (node (node (lf 73733) (lf 206716307046456) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 3424627) (lf 125905692565667) (lf 125905692565667)) (lf 46734412128323) (lf 53332555767885)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 1187975) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013063) (lf 1585320401457348640)) (node (node (lf 10330428900450345598996) (lf 3260711) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3557187619) (lf 2080913) (lf 3557187619) (lf 3557187619)) (lf 16040714443) (lf 130857387475110)) (node (node (lf 4228112411) (lf 3408207) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051482) (lf 138551887888456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1540282755446259734) (lf 7181475885))) (node (node (node (lf 1630343) (lf 2072795) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 3416479) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125908377215173) (lf 121510733455517)) (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 14630838362) (lf 3020251173) (lf 3020251173)) (lf 50033081278531) (lf 8302034753247350751392)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 98967321215016) (lf 101716973625493) (lf 101716973625493)) (lf 123709085573325) (lf 66527500738601)) (node (node (lf 8191210140627843104918) (lf 3424599) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389107757) (lf 128657222615126) (lf 8389107757) (lf 8389107757)) (lf 136904298930391) (lf 62129856897071))) (node (node (node (lf 368669) (lf 17249067247) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 11275378728) (lf 26940786663433) (lf 26940786663433)) (lf 98531217785703672605851654) (lf 53332690034767)) (node (node (lf 117108525670547) (lf 3326229) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 2080903) (lf 7449485359) (lf 7449485359)) (lf 630859) (lf 57731139264549)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (lf 6107619411) (lf 136905372803301)) (node (node (lf 1008894837821472912) (lf 3490145) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228341791) (lf 131956428636256) (lf 4228341791) (lf 4228341791)) (lf 9150593986187843240088) (lf 131407411994831)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153054011731804368) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3285391) (lf 29140078370853) (lf 29140078370853)) (node (lf 6644342851) (lf 138554572243056) (lf 6644342851) (lf 6644342851)) (lf 14967070875)) (node (node (lf 1302663) (lf 141303956250849) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 15704563818) (lf 101716705222821) (lf 101716705222821)) (lf 44535120453641) (lf 140202699579551)) (node (node (lf 10671546515) (lf 3178785) (lf 10671546515) (lf 10671546515)) (node (lf 3288703017) (lf 15302008932) (lf 3288703017) (lf 3288703017)) (lf 6375989323) (lf 108202919607636519910162470)) (node (node (lf 12684894365) (lf 3375433) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 136351925076026) (lf 136901614280857) (lf 136901614280857)) (lf 120960776315076) (lf 7181459531))) (node (node (node (lf 1122437) (lf 141303956185305) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 68725987057693)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 11275395112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119311039013061) (lf 123710025212121)) (node (node (lf 88520954929301) (lf 3457321) (lf 88520954929301) (lf 88520954929301)) (node (lf 11289668610479358230546) (lf 109961363914776) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 8781650092566125297862) (lf 57731273498697)) (node (node (lf 6375858207) (lf 3260753) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 123159530176596) (lf 1548349) (lf 1548349)) (lf 119311441649815) (lf 7584129101))) (node (node (node (lf 79791760533807327459983364) (lf 2089147) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 3539325) (lf 127004935774371) (lf 127004935774371)) (lf 8412670172895966150788) (lf 139103322218709)) (node (node (lf 46732801122323) (lf 3326221) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 15301927012) (lf 4094009381) (lf 4094009381)) (lf 12175328513094859710530) (lf 9445746396616225063072)) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 117659019165736) (lf 101167217803412) (lf 101167217803412)) (lf 123709085556937) (lf 62129453998121)) (node (node (lf 53328528793625) (lf 3359067) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 17047404630) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043033) (lf 13503521126143398363182))) (node (node (node (lf 1417361) (lf 141304358887615) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 12483338298) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007083520195) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3277079) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 11275477032) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 7047258181)) (node (node (lf 1286173) (lf 3408193) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 125356405981236) (lf 31339638497305) (lf 31339638497305)) (lf 6107586579) (lf 136904835899561)) (node (node (lf 3422855203) (lf 3391845) (lf 3422855203) (lf 3422855203)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (lf 1794139) (lf 140203773452463)))) (node (node (node (node (lf 1204359) (lf 9445818464106941382832) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3408241) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 17047715964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 53332555817037)) (node (node (lf 1695903) (lf 1157564758855909600) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101424440460528091144) (lf 9371950412022486253726)) (node (node (lf 7895918115861830975622) (lf 3457315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 15704662122) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449862223) (lf 131407277777095)) (node (node (lf 14832607389) (lf 3490121) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399003) (lf 117661166649416) (lf 34638710399003) (lf 34638710399003)) (lf 120960574849172) (lf 13355938164155175485482))) (node (node (node (lf 1105927) (lf 140754200363224) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 3449251) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 112713432342723) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 12483354682) (lf 102816082649251) (lf 102816082649251)) (lf 8560262142083443769540) (lf 141302345490649)) (node (node (lf 119307817394327) (lf 3195179) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 123155503644696) (lf 29140480991253) (lf 29140480991253)) (lf 62128917192783) (lf 62129454243881)) (node (node (lf 12819112095) (lf 3375445) (lf 12819112095) (lf 12819112095)) (node (lf 8389107771) (lf 131955623329876) (lf 8389107771) (lf 8389107771)) (lf 118761685827734) (lf 8389435469))) (node (node (node (lf 7379382255801213173892) (lf 1144052859522465978) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 1089543) (lf 11745419427) (lf 11745419427)) (lf 56629748359235) (lf 139103053717709)) (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 15704580202) (lf 11611234469) (lf 11611234469)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3506485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308695) (lf 126455112319016) (lf 12819308695) (lf 12819308695)) (lf 8265082710607389065360) (lf 128108608659657)) (node (node (lf 6509830173) (lf 3277149) (lf 6509830173) (lf 6509830173)) (node (lf 139100905971869) (lf 128657491050586) (lf 139100905971869) (lf 139100905971869)) (lf 136903762026697) (lf 132507192090831))) (node (node (node (lf 1679533) (lf 17114587327) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 14228168788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 7822230220957683957892) (lf 3424537) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 13134550210374361710628)) (node (node (lf 2214830101) (lf 3522881) (lf 2214830101) (lf 2214830101)) (node (lf 8120639529) (lf 136351522422836) (lf 8120639529) (lf 8120639529)) (lf 51132995624981) (lf 132506789159081)) (node (node (lf 6644097059) (lf 3539301) (lf 6644097059) (lf 6644097059)) (node (lf 4228358177) (lf 138553766936676) (lf 4228358177) (lf 4228358177)) (lf 51133398278219) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597587) (lf 679987) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3506545) (lf 95119098552483) (lf 95119098552483)) (lf 111063963566275) (lf 68725718605909)) (node (node (lf 139273) (lf 3195139) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 2080901) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912455614661) (lf 53332689952801)) (node (node (lf 18143619768329) (lf 3309861) (lf 18143619768329) (lf 18143619768329)) (node (lf 797232803100295312) (lf 16644186232) (lf 797232803100295312) (lf 797232803100295312)) (lf 14966989007) (lf 130857454854342)) (node (node (lf 2214846487) (lf 3244363) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115739) (lf 126457259802696) (lf 34638576115739) (lf 34638576115739)) (lf 1540282755446358086) (lf 7584178253))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 25841275035683) (lf 3187075) (lf 25841275035683) (lf 25841275035683)) (lf 125907840311491) (lf 139103322218715)) (node (node (lf 82814444134824463330082835) (lf 3211529) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064430763) (lf 14228185172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769480) (lf 141302345474265)) (node (node (lf 119309428072601) (lf 3440943) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363446580124630417428) (lf 131951596797976) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 101553310987325458780586000) (lf 66528037642341)) (node (node (lf 14966579355) (lf 3490133) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860061) (lf 119861129461846) (lf 68723570860061) (lf 68723570860061)) (lf 119311441764553) (lf 62129856929895))) (node (node (node (lf 630801) (lf 17249050845) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 1187973) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630151012419) (lf 9298154428528259072156)) (node (node (lf 86321931657363) (lf 3178773) (lf 86321931657363) (lf 86321931657363)) (node (lf 846773498580123812) (lf 16644104312) (lf 846773498580123812) (lf 846773498580123812)) (lf 1053962173263995074) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3359035) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752191638) (lf 138549740404776) (lf 12752191638) (lf 12752191638)) (lf 5839167571) (lf 132506789404841)) (node (node (lf 123705863954585) (lf 3375457) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135011022429847708) (lf 17047437402) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 123709622395033) (lf 132507192058031))) (node (node (node (lf 647185) (lf 141304359002353) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 14630821978) (lf 92919941079177) (lf 92919941079177)) (lf 7896134315035445444742) (lf 140202833862871)) (node (node (lf 10256524826167014998022) (lf 3162395) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 14228267092) (lf 16040452267) (lf 16040452267)) (lf 14832738501) (lf 127558718357668)) (node (node (lf 6241361941) (lf 3178821) (lf 6241361941) (lf 6241361941)) (node (lf 12416622761) (lf 116560715481146) (lf 12416622761) (lf 12416622761)) (lf 1531274456545771540) (lf 8855486620552901755048)) (node (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010400) (lf 136354877866086) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 50033349713947) (lf 7584210993))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33462de85b50cfe2a72667c22f0df9001607c800514ca08f466780f9000a2994668823d19820d945348325115229b2668c121000a299411e80f9005600a4664ccc11991333e54a838706c1256645c8958999b1dac37e4ccb8b8e320a662ccc513713326534833f198f2544662c8b1198728cc4144cc186fe0d8265fc8b7137d32f622985b69977160465cc9f3143a26f265bc33f196b26fc659c9e912ad32c652389b8995f0e3441e4cad8dee32ae62c89549953111c3814ca7845e0d2a64fc70b192331d45184c8f8c322172493c45b0e15234e36886f6914b2654031ca1d1471001609080f900c600144938a95047a22944694c8d90922a624c5c54d0d9522966448a69114a0c944a788bb12be0ec44c583a4991729d42e9883693170f8c1b249278e5208f43a6873b1522322c544492594b2000c529808704922354032ca2f12490016031823d0242069407c802b004e001454a806504f224ac4588951114a234e536836511530fbc54e48a5991232945344065847a0fe41718c8914d2018452c800114a6019404388d3114224040ab832507f6327c1d283a19176257a032c50300ca323c536406587420d92002c1210056009c6468005024206940308a590006000452982e300ca29b40ab89011142234c491882d010e092451888bb1386328442a8a7c8743296c52a83ed07d6026a032c2e3000a018c08c8a5514b60094130805502420694032806114b200b40158029004e000452988a5010e2344469889d114226a4480882d02b228c45198a390ace22ec45888b512be26e44f7899507f20fec0ec8315074a2a045488543103a12742c086f714e229d454285550ba20e82452c1a5114a0fe41fd882d146222ec4af89c313f20e9440e881f192d2296171823d00c2000c0008a531512092449188a1120220b40ac8a311472159c33788bb116a270c4ca859f18f6114c5388a9d062a2a443ae87db0e490016031823d0242069407c80610056009c0008a53020623ac47688ef11422294454890111aa249c4c58157000a2a546448a69194a2544458892b192209e2652c325193b00ac014833e992308f4647cc8914d20c941fd8c9f11760fe44af83fb07490e8e23a8c92800b29e452c802b004e294c0028243010e0e8c646c2791277324449743a3905a28c45198a39117622c445a895f137227bc4ca8c7b14e20fe408c8a5514b600941308055005a00ac01483fb03b20c541d28a811522207440f85c50aaa1bdc2c08a8514ea0e863b48269888e1302002ca79047a00b40158027000a000c5298a89049209a404282e314e211a413c849907370ab449843398eaa20da174c499055b22dc4cb4269805a00ac014826908ea28cc64988b114ea26e44f7858110361bdc6474063847a04840d280f9005600a417482ad07420e8c1cd8063191a24ec39d8a95191229a419c8951116225bc1fe4c998bae20da49dc1a5055a0e6c1d1812101f224ea64bc4630b3e145c3854c8d80c6069417482ad07360e8c11e812101f2018452c802b0052000c0008a53151209244918925124e228445288a9120223544778159010e040c337856712761ca46468a95191229a419c894f1176270c64e4c8d8e521d345488c8b8e4231f63ed8a9c927700ac014802704f224ac49788b1116a254451c8c8c926f11d4391426998fa322a031c1a505d20ab41cd83a3047a048407c806300c22964001800114a609a449d8159193229e42b38c97193e22ec4e18a231942021c46988a1126e0abc651c6d9104132862b3866f08c6167a64fc02b0052253c5188c8d867232345344c9785d208f452c800314a6092464b8924993b167c64dc4530e453266174823d01f229640008a530b36040c4768c97914a2354043850314b629541b28a9d07e60fc404d4c958ac21602649c5bf0b6d324645a8a391055323e54287570e45320633f86cc98ff20ac62fcc5f12a131ee016802718fd24ee13482e9047a048407c806314b2000c5298901120a228445488d311d6248c49d8087055e32045348c7b13f222ec5188c8d9912322e4168a9499130e0c1b04c878b8e32163ad8c83911e20da640c121005600a419c894f117627e463d4c7f8932141c24e4c7d88ea1d843914c7b800600045298103049231e623186d90f921c2a156c06300c2000c0008157055a2414507893a98ef0c941de833a98eb29444fc4c73885a1bda638c8850bc220ea637c5c10b6931ae2958c6a98db1fbc295809a98d70c1404d4c698da61e5a633c7bf17c531964fc8a511251318e210857c98c327bc62fca471465317659b80d516d927fe50e89fe98b703242bf4c53918a314a62cc8b513e5315e216857c98ab2cdc2f18b9a989b31344e14c538f6201aa628c8b1137215fa627c0cf0afd313645d89b698971c0437d876f0465312645d89c30b3d311e39488369877003c10a8c3a8c93192403c4c458b9a16da621c8d3118f01ac45088c698831efc3864c3f9136003a61ec00f187701ac44d8a3f118930e623a85b2986f10b45cd4c35801e021c44f8a4111a530ce469808698631eb45f34c2f91662922616ca2314a228c2615c10d0b6d30a63998826984f09543914c25840e1c02611c4410e01308622386fa983f03bc2ca4c1d8e66209260dcbb30e662eda60ccc1917ea2ffc3958c0c983330645f7873317e53066396873f17f9) (q (ReplayFast.packedGroup 6 0x33442e38a810b8229d42e58a71153a00b4014887d11062a6454886291a91351e6a3858499d726e452389e099a3296c52a836b06ea29a45328cfd191209442db85b50a52071404d4cbd94f203e46688cbc99bb207c2c04cd18b8229d42e38a81153a33740168029004e33aa65ec0f914f235bc6688a751aa629c46ba8a81106e1ca4695802d004e26e44588991197a12626bac02d0052009c0ec8ceb825a23d445889b90b0a18a430a8ceb1531334601480271aea22d447c812d03b233445404d75906e1ca42db8453005a009c4ca84991aa629c26b9c419090135c61f1835e9adf29e407c802d0052009c54e888510fa2a0454c81d9025a23d447b88b1116626e44f18d6f18de33dc53a4d6f8cc61a24353861914f935b629e849c9ad70e0c41e4d519aa23232499c8b9126524b651b892c9ad3071418083f49acf0d0c6a5cc2f10b9200e65d8c72800b00144018d4b1529359603c84490e013236016802b11a5200e00280f910060f8c67e8c8d14d130be6178952991b0dac6a18397078a22866468a6c9007228400280f910062a746b28d5f86ce00b4013836b06ea29a45328c8904aa20e454487290ef229c4174cd5f08ba0ba45004d6590060dac534886b19f935063148d411a0d358e61789ba9ac31b443854d5f8e5208f412a87790ede2a245388a8508ba357636887109ab7341c53a4d598f462a12401c029004e04b447b88f9116622d44b8892f132a200c6aac88114d2350c6aa8a9c9aaf09543904881805a00ac0138c89070608f441c87291a1609d44408a709aab213c53683b710862a6249dcc89047a24ea401c3ff153a21f44018a989aa700b40158027107620dc1c387290ee61d843b68a6515222a2454283150da209e437b8d519a3e24aa450c0051142352e1bc8d4a9a9f11d438f4d4b8052009c68e4d3f8e9a2994480c2551981228603081a50002294c08188eb114224040ab800501f22a5469f83e3072e33f4534836b1a8700ac0148027025a0d0c69888f49a7f2a5403081a50002294c08188eb114224040ac815714f2001407c8d3f1a86352a6a6c3010135352e1b3802d00520dac1ba8a6914ca34dc41c85c70b82172c3ba8a8114ea29c454886151a93161429e8d4793761ab46a2c8b313c5350e69f802d00520dac5348cfd153a21f4442887115322a0463783b70c3229d42c28d41937e217445b8a4c9a7f00b40148027025a23d447b88b1116625444dc8971194a29a469f8d370b8e17045408a750c2a161269fc3ff076e34f654c8d3b90fa2a7269cc75b106d34de1c1883a9a6b34c44b74d3391f622dc6994d0b8056009c39487791a1534ce51d88289a63291c4a84d2f8a7a2a42696c739105534ae64a8a7d1a5319d42da4d2788a61262692c5551a471ddc40c4d219322347e52389ee9a3b20a40968d1b947634664f488fa9a2f31d44ef4d159a0a209a689c773106d344623a85b89a1f110c2c74d0d916628d247fca3f11fd341651a8a3712e133ee3bc8cae99d7211c53e4803876e33ea1fbc4d1083d0016002812101f2200c1fc83f707c600ac014802719d620a454a8cfd14d20d0c4a888b1125609bc532838706bd33ae1f1802b0052009c6754c7d86921c02401c1d9150231f4002812101f200ac0148803152a341454c8d09127629a468683c506853436015802712a2255c45888b7125626fc6838a750ba620ec41b83870e52342e13a8a649a132a044428a9c9a0f00b40148cfe9a0b210c54e493b805a00ac014802719120e0c41d88390ba617743948a7514e2157c2c089b9116224ac4c8827511031264532845d04aa2a22401c88103b22a04002812114b629540158029153a0fbc1f883f314da026c4218a99076e20a45198a35147222c445988b512a225c44ca834307fa29a418388031522221c3f0854d1029200e0168027127620143d6880314ca12745428a711a0708bc3b886fc9a03112403c493b8056009c18a874d127609ba440c0f9024200140ec8a8111022a7267fc55f0b0133f61c1835e99c30edc42e4c8b916a24ba440c02b004e220454a8885109a210c427835f14fa2a645368383070e29a45328c7712a2255c45888b7125626fc13a8c950e52322a66dc821129e294451148819102210c1af8a9919f620a451a88b312e228cc458895100560edc63b8ce107fa29a4548830706fe299466c8cdb0e522a243ed88109103221c440882915222a645198a35116222cc4a8897119c233ee4278a6c99c300ac1db8c7707fa29a418a8ce099f310f42c74cf78c52161267accf1105133ce4158cf190ba33be5198ced948e2912675ca33147222c445a8951125e0d0c1378a6919c329941bf835e98fb29e463e8a9501f23382674c5c11079339e1c38ce299cb170441d4ce384aa0d8264ac02d00523252670ca9d19bb32040ec8a809993172c41b4c818b8e337263eca79000a04840d280f900c20004529810311d62284480815702b232045448cc914ca3364394874d0ea22a44538847518fa1c7a664c255198229a41928cc899bf16f466ec67f0b693326015802904aa3322640ca79039207645408cdd0e661ce45488a710b8a155454e8887190133760ec8a81105628c466988bb103615844fc8a750e2216f465e4cdb8e763366015802719af24ec13a406380c624ba66ac68b0b75334e0168029146622c44dc858114ea) (ReplayFast.packedGroup 6 0x1f6c38f4d678b8616da6afc7db101d356e22385d9183d35663ae87209aab0db44144d5398c220926a8c81905f2203a6a4c2230df935064588d3d93c21a9a69dc24d06c134be6868824932b28744ca4d0b8cfa11c42dc4d098fba1c7a673c6650d4d294e22086fa93df08a437e49979ab22a324b3ccb11465256e4df88e9904e22dc51d48b5847a1c8235dc4470b2916761c4883a85d30e3c41d4121871e20e2000ca95024200040028a6105d23524394802d004e176c2f185e10b9e29d45388a8114f222d468342e986ce20e2000c121152a0004174836914ca1dbc3ba8a8515221eb469e42e986ce001453082e914f220f42ed85e114ea2a0469e83c51a810ba60028a610203173c41e400194d2048454a800106ce16744178729000a298407c8a5b14aa00ac013802519fa322411e810115220ba4532831504e624ac45889b913de27cc02c814701de356a174c82f05d104063ba8966800329e454a812106ce29a42ce882f0e52001453080f914b629540158027004a0004529810119fa3224474823d113a256c1be826112ce2a4418a8273125624c445888b713de265c4f98a7100b205246738a810d7616d2673ca91005a009c6b649f38e521db43b088fa92cf20bc0028a6101f2296c52a8025111e1dcc02c8149028e06340db81e48b3b0014530883d0b9e167453c4121952a04840028a6119ce29e41c4802d004e20e4394883b0bc617846848a71150222d64dc89bd116222d44c889f312ce1272684c5db1ab5339e0028a610b9e339c41d4cf7924a24a2090ca951a120484534800514c233dc2ed8a751a5e34f267bcce7024229a441e8d3b0d322a6468583c519ee18644268a7c9a7f291c4954d2f878a18a467b4d2b847a0d824b3c9671a5d342e0158029153222541e2896719560d0a67bc02b0052359a673c0050712298266cca37138d334e3888c6504e932f6626859e924b29444e148819a8a1a8a090c925000a29841c780f9110220ec2ed8a751a0e26f445a8120910324940028a61071e03e452d8a55004a16744178a9d18e233f464483f3047a0ba444080590292051c0c681e48b3b0014530838f005a009c54e8c7110fa220c5408a99152220f42ed85e314ea29c468386290a7a26e4458899113c2125c2ce86a2924b29e40028a61071e173c41e8729107603e452d802b004e2a74638887d110624945408a99152229d446d89b9116224ac3d68a850ede2994646c31504f12206394876d0ec2220468549678e521d6c3b388fb91f62a22492c38f18e2173c0778c6f028a164c347819103c922065448d51150900160028a9506f2220247dcc8d1509228646b8a0f12cd22064408005152a03e454e8119005600a40138829146628ec45888b712a226e452288fb1a0e04b453a81c903b22a0465e8925114229a265eca5b14aa0fcc1f783f114da32f404d4cd18db21ccc666c45d0e1532f63418843109621ac54c8a8d076e2174309879d0d961534548492594b62954012835f06ca0dfc11e8a6500aa33643a687510e8e1ca45488a71150a17442aa8268910303e40028a9514f222041b9802b0052009c4148a33147622c445b895111f60cfc096881f03b2334c54048af845e3332440c005152a0de453c80f90052009c4408a9d1a6604b40e481d9124922060028a9506f229e453480f90052009c54e8d33025a0764540867f110e2a444408a89115e34fc41648af947222d44ca88af0b75220633f802d004e1ccc6148a33147222c445a89b9132a22042e28a711a4e16ea492ca811052337c53a867f005a00a40138a33147222c445a89b9132a249444049db8c9e2192497ca3f13b524962e2858514e2184c2dd86cb08a614c424b48af805a009c2298475115e29c246dc02d005233da457c74b093122a604388af11b5220666f8d2b14e9048649789951101001665e800501f2249409088a91abd31ee1de83a6915322a4668495f8a7a1aaa454cc7b19fa322411e836702320dd453282551512342469e83e3105e296c52a8025115229b41db8d4114ea175c02b8a7108ba339c45d895f13f20e9c40e8a9d0e22220c39a8a9099cf00b4013896d131e100424c83070e5e0a841178a8498f731ec668c36b14d131ee1b3883d19120ba41ba8a6485d31ca4016802719f61d8c53882e9151124ee4fc8a51131d249607c8cbd01fa3344492802b005231ec0ec8a810ba629d449d8a691a0e26fc45b895711430d0c1e288a098f700a4013812d11f222d449789951aa922861d888a0924b24940ec8a81039234dc534802d005600a4013883b106e354c1c3872914e2299463d8279125624c445888b712a226e44cb8343093a0f142988a990d9e184c327858514e931ee394802b00520fec18a8343152225543ad8767116a2a2454289f3191924960138029025a23e445a8995125e00b4015883b106e354c1c3872914e2299463d849904ea09e4184845d124933466848cd1106607640138029025a23dc459897106be0f8c1ff8a9d10fa0fbc54c83b714d933460ec8027005204b447c88b5125e23dc459897119a229a46a183c51a793346015802719fa32241c183e3047a20f41ff8729075e09d41a5828114c932f653c80f9197a04846688d490b9629c42e38a8106ce00b4013837514ca339c41c8a890e521dd43b78a91150a14f46468d21093935261b3883a99a3))) (q (q (ReplayFast.packedGroup 6 0x393e5938d4500e201b47278b1f0ba6397a727c06d00e22c9c7278e5f9086197a46ac8d5010d393e5938d450d7e17443278e4f164536163948d849c9f2bec05680ab1cba393c40a4e5d963639663ce8e3c9ca311742d24e4f8f7a1f6c7298b130e72117464fcc9f1049386667788249c2f1d4c37d4deb86f22baa6c2c8170e7236126a2c06d00e2376432e49e78e96279c7114d3f810e235c50788ef01fd27e60ec86a713cf351441648d386f637ac57748bb93d2279a459c4b915f522c65198c288e2f110437d8717083d1a260448aa700de01b470c86891c9e394470b8b1f11620e0c69f88b310e233f408b80e9069a39641ef48b39162385c58f8e4f1c321a2404680891a6e174c42686909163393c5798d831ca22c8c1e28e17163e38644fc8b1b0d122c0c331861319c20c945218a45149222ec45888b3138624ac4b789e112a627c472e8b0b0ba618ec359883710762c1c1b38389070e159c19e8aeb15de0c5446984050236168272ec0a9014e1a8c353853d03b22bec57585d7071220f40a5877901922bbc1b4833c9a7f02a4053838f0bb6392a4e3cd3f1489220629e8881138d396e3aa86fc9cb3213c7274e55877a217270bce55148a22c45198e171aaa2bca70bce55148a22c4519868913f22c6c7278e190cc6184c70b8679161638ac70a882915f62bac2ec8dfe9c2f395452288b1146639443448e1900e201b432e86af105237fe1bc8e1715d604140778dfe9cab39445918e4f0c2638ce6708d83909e2bda4fcc6631ca2393c4fc8883163e184c3598b0b1c2a2bac70c886d1b062c8c1b3838110522bcc5198dfd916229146cb4d83964638545758d83146622c45228dfd1b2e2bca6fec0ef1c260d326c1c0ad0156377440949f99ca22c8c7278689160638643318613015a02ac7198b1f1caa1ca43b38b0f1cb2217452188bb13f237f46c14e599c32394459183af078a2bcc1c18d370b120d3272ac0ad015620dc41c88170bb6175c2e983870f7a1f6c7298aeb15f62c2c5778b1303b2117439e86a71a2e1c2a719cb23015a02ac71987bd0fb61f547298b13162e20643948ddd146222ec4fc870b08ba395272bc92513bd39563d18afb0ed22c3a729c7db0faa2c4c36c8b169ca31a2470c808d0112191432786909c9f1a2470c808d01121a5431d86969c9b1eb458d4e4b81de052a344c689164d39264298b169c8f1a9c42e8e4599da2782721c389029139063df8e3f8db21c2a4a8c9e113c622c4459895113260cfc24e8e35819238d271ec84b162d38ee49689e29c7302a4053836706f22bac08685c302911a2603680710cfe1a24421865c9c6f04346b34e3588421652719c0ad0156205270cc07100da3864593867f0d12196a718c2130ded38be2e782e89c5b1d9c40c4e2b8e96388c6a288249c5311d43b085cb097d389e2e5883c9c4b035419f4e238a7a1a8a4feca3713f93886109833b195631ca70fc0d5198b33142bf4e1d821a052270dc379105135064e28a47144926e66a089b8989b157c22e842d0b3e31342be4e19811a0224038806d0c16197c42186969c2f02a4053836706f205245754e1586f2076441486a71a8b351451a4e13875e217245bc8b7137e37ba65eccbd1bdd3846109834291a71ca44698b130ec21d543ad8afb161e2c6c02582131919234e3948453015a029c22e8afb0eda12e458784210426234a707c31504ed383622984b89c17270c45d89df0d4d38260ec86a69c0f0dec7014dff8152029c0448aa71bfe045a702c9251461380e3a8882a9c03032406a834d15e523a647489ca9bff0e040a54dfd8faa20526fdc0f919f937e633c86ca9b071dcc6c18afa9bef157c2be4df58a7a37ce33286a29aa71d146a98c729be30e3441c4def8abe15fa6f6c1cf0d55360e58b86d3015a02ac6c188150eb61ef46668b129bd702ac05383671b2530b64108c2d105537a612d87269bcf096c391497783b2257a45cc8b912ed37961ba812c9bc70e0c1a54de18e5a20926efc45d0e21377639488249bb71d1c4124dd990862c9a6ebc42508aa12626eac5691139374e3328dd1960e373e4268b269b9b15844238b069b971c641b24dc98c2610842cb4dc78ac6159461e4dc58eb6222441c4dc381920d3a6e0caa314b6027406680d3187936fe42183f4913f290444f4dbd83b210126ddc1d71887310c0434db988a616923cbc2cf05961012266c79709ce13326dbc9f91b6b22ec6d9ca31104936c6068833c99ff035467f4daf86da0c941d8833a9b5b2c4c3ed8814918b23140354dab815a02ac40c4da9878a0db467a4da799de20a26d2c7db102531166228b169b47157c6d0c0d50afd30fe1b98828913b227461f4d9f88ba167a6cec82501aa36666cc8a3a9b3729346ccccbf0afd365e1e2885c9b2b035419e4c458f462c3a4cdc10d18890f7651f899a87b70f7403983da9b27095414f4d9189f61bea6c7c7df04b21c82684c47d1a11363627f844a9b1711ec38f85bb0fbe1f7408a809a889f13fc2274d799af2362c5a587431739362e3a7874116a936263ef88169b0f2f0c3958bc49b0b1f6c5894d83815a20626c0cba90e922fe26bccd7917e535fe1b78d7d809604b26bdcbcf0b822ef26bccba30e922d6a6bbcd77173e1d245ab4d778e5e1cc45a5464b8b6a129c2dd46498c9619226bac5df0d9935be239871e9adb) (ReplayFast.packedGroup 6 0x24264f48908817f27a405f494193d2272a20bca1d082d0bce50e82f283fb28740fe4821945a208249fca2b1041245e5138820922b288c410490d94522082371c9ed0dc515c64da85708a33269428c490b934e146220bc97b082d24264be8416865f253419742f392820bca483c94305e5237649f82f283fb245c0fe48d9922a07f20d8c90d0361235e48581b08307241c0c148cf9212060a05fc8dd017d021e46c80869197235c043406b919e01aa464c8c900d522b6465806a801f22b400748ab9156003a453c8a7001d228e451800e9c431d247104d8b8036362a76ac0471da93cb60158f2c9d931b447644cd18f7e3342780c3911e013b4e0238ed29dff0e4477f4c6d808e31b218bc0a3062d076e05081da81b700a406d40dd8052037210dc02b0435085e0158216843b00ac10e421980560862081c03b020503fe01d80fe848f00f41234249807a0922232c03f08c911a601f846888cf00fc2334433805a10ca218c02d086110d601684348a7f029429f404f804e013a026c0270099150e05285428a8302942a04051804e014206cc02901b136363b68e269ae7011c6b9455d806a3632227c035089d121e023848688ff011c23f4483808e120a242c04709091206023848080b3010402c455b815a15722abc0ad0aad1566056855a81e702b42ac4031806203ca07ac03101e903de01880f6863f02ac18f432381560c8a0f1c0a903c5079e05481e680ab010402a40578082015a635c04718d5045e0218116889700d4225432181560c8211dc0330475079605481e484bf011412f444d806a1132228c03508a108e60198238846b00cc11a4237806608da119c03304653a9627b8ea49e673b147604f318ede20f2797c5c710753cb636886db0dba226e0078219113628fc48c4f2b83b20dac1ff43e180ee0f82651c47d0e4d28965238a2519453ca64088521103134be3a28d2e9e4f014c25f4a07943a281a792ceed176d3c8e68688289e43014c0a54c9b847a326a4a9ca3712a528165238a049e3f159c5d548d191a2021a71fc45d1c7d3c7624d849d081210d278dc62f1e330f3442e4f1781a20f3419e4f1582fe0cf2466c06b13ba2332789c5670b3d3c4630c8bac9e1f1bec21084949437286c50e89e49e1b33b44e24f0b8da22ec2784c79d177522864508086913f227c0074983945e260a783c2070e053c16064833c9e0726ac4c0ca4113013c063bc883f8bc620fa77fc0530bc6052277ec7a317693bee22287029df31de42e5883e9def10ec37d4ef588da16ca779c1c90d553bc63cd8bb49ddf1dbc41c4eed8f3a2ed2775c7791c4d3ba63bc883c9dcf2edc7708bba9dcb159c5d64ee3888a1bea4c3ca3f130d3b863d68bb09dbf1eb45db4edd84aa0d7276dc84517693b6612d83649daf07040e28c6e9d1b29244f1862f1d1a217276ac47f0a3a14ac4094ed387da31aa768c3ad10a60bfc15e46598cb2195c03c46558ca6195403c4ecf8cd61aac283859e87b301d403b83d89d9b12b42db4ecb838a0fd2764c72d104e32443884ec7869e0d2c0c980f49d8b2134761c85517253b065ef8ebf909e2e0a75ec3b717153aee3ba8df09d7328944104eb789161a8a690cd21093135360228d4c9d6b0c6c3f188169d67158462b4eb18b96344a757c213085a32e2756c7670e053aae17b88149d5317042c94ea78da21b4c5fd48d1947e2342752c41b09b536d65ed85d7173135064108d410b3d283651f8a0c938736d44e14ea3864a0cea65cc57d19721bda750c3ef06c93a7e08d8dee9d3b220c41b4e4d90a2393274dc61319c122ce05680a708a6117445948b781aa22dc5264e2d961e02b40558e2c9d331f4c40942698bae09a24ddca3713753a5e43e8b269d2b220c59349f1946e27c247bca3711ed3a4e42a83de9d23373c51a4e318da21cc47184993946e264a747c5bf1871311605680ab102a20643e9875318893a360bc86a69d17213451a4da59b4a2c4a744c22f0e013a1e3df870a9d0b2c8c3ce8851162d3a0e21685849c9b1e8c58b4e498a7a35160ec86ac946b1a2405680a900da01c46a28a350cb6197c42f86cc9c7311746ffc59f0e1629164ff89c8946b376451a8b0f1a8a1a2405680a900da01c4591865d0d9a2914726888f163e0db471c8dfe948b1a240568d45015201b4038865d0d9a28d47248b1f148a1ca45918a35161e1eb43968b1b162602b405587a310261f4c58b4e49964639245874e7b9a1a20b2522c689015a3514054806d00e219743668b23146a2c3c5228b1f1c93223c7264a45946a2c3c5918613104e28cc5238a4519c21e8c7244a359a8a1a2405680a900da01c43098dd91646197432f86cd146a2c9c4428887109e2c7c58d8af71cf638e4740cce119de209a73fc3e306b939963aa8720946b1a240568d45015201b40388dd90cba1b3432f8b230c262c9c4428887109e2c7c58d8af71cf633845248a37146a399273ec85315ed39267248af684d31db41344e7b8e521d2c1348afa9cf3159c6cf4269815a029c1344e7788a6167a73ac315100d39ce50e8a1a9ce31174737c53d092939b63a58e6b904a39a64b3857c9ccf1d5c6104e65905a35546ffcdff15e5398e22e8e231cae167a730c7691841393e37d844715f5351603680711a8a393c58185bd1bb2197a659c22f0eb21bfa4dfc9bf19660cf272fca331055)) (q (ReplayFast.packedGroup 6 0x98e1318b7a92a315bc2b681531869098e19285c110760d9c41b876d0eaa1d9c3948bed16c230446018ba90a7a3d9430986a3108a278c4f28c0b13fa39cc36c87bf0e1a201c131826712a13d962e088370eaa300c3b38c110e523d944aa8e73108a302c3df8e749ef7301429e8ba09ed31d543b38f990a7a2ff27b2c5c110760d9c75486e381923dec19e411b9ed21b8c60b86e51d72046c60a8bed153a2b945b08bcf177a2f7c7b28b7a9f430ddc4144f5399d615f2624cc491461046e75c8bed179e2ef45ef8b7b0c2a157c1928fa1108a302c7a986d91a8225e448a845308ba27144f089b71752168c35186a70afe15f4298811b084212dc2f18b449ea70c945e78bbd0abe2fb430a8a9d106e20e41c48b450bca03542448def136e24944a689150b3e168c30086df0dc203ec7a94fa98f1e1802783c4211e0d3e9e06a86150afd1b8e7b486e3182e3ae45f68b61179e2f7c5bd8567064a3e841b483b1164a2b9454e88370bb6175c5a28ba91f46254c7518fa5840e1bf27d1c1d9076225c44f18f2b14561a9c35583e507ce0c3c30d86170a66310a7d0c7550eda300c5d4845d1a821b647b34f9f8db238e27cec2070f293e6e18a836907f93e663aa876d173d3e5e0ff8de70e423e56295847e9f271ef44074f91888e1db437d4f8f8eaa1c7a3cac7670df91b8e7b48b7b0dca3ae41928c1517da2a745728b61179e2f7c1b88567105228cc51c8a31147634c44b289791ce6249445d859f0b46104c1d88daf067a081c10480af11561bf43ca86e308ba1c047c4c44717511e5636c8c030826159c5928ae5153a1ca43a9875718222ea422c8e230a7a186c30b86ab033e1e5440387a10616310a3cac6e10f2a1f0c7c44f8d8eae1bea7c5c441083d3e2630488d502aa228a7c3c51d0aad3da67b48bf89f0b0dc44144f83946e317c6aa4f699ed22f3a7c0c11b0d4d3da67b48bde9eff036c45388e49efb1d6c41c4f7b875e21927bcc5db0b393da67b48b7a9eef03e41af4f7582aa30f27b4cb61064a159c7b48f569ee7238c4644f699ed2305a7b8c53d09353dbe2eb8f6d8ec220da7b5c0a501421aaa7b4c6d31ecf21146054b0797c22f0c3328bd292d72c1c00d8017003225aa7b2c371064a157c30a8829146628c451d8cb112f2249445d859f1eb21a8a007c433001e26127acc4130a0e15fc2be80cf091613a47ac4f638bc616727b0c32512f13d7e3cd8c0e9ebb0e2441c4f5b8da21b5c7a94f59886625fc4c3889d0dba119a7abc8211eab256451b4f53807e1434233800f13193d461928cb11a6225e419f8ea30daa1b5c06b80cf077222744628f4f8c4e3d36217857c9e97210c5c84f4990862de27a3c84317d53d164218bf69e87210c5e64f4196d619945b44f3f90862d7a79ecbaf175a19945d54f3b90862f7279cc5670b453cde1bb8f3586da2d1a51bc3b1146d3ae65f68bcf0cca2f7a633c595083216da573cbe90c322f6a571c68d0d1e006a56fc51f0a5212fa56dc53b0a6e310a56bc37b009609e2569cbed0c322f7a567cbf90e8e2d82565c2ff06060812563c2590e4d2b0e3ae871e957f1d1c4fc45258a52149420f4abb808e010c2db4ab78f3a2cfa559cbe50c322f5a557cc0b0f462fe253fca7f180a2aae3d18bf2954f2d145f68b6117522a9629e804b09352a6e04a8694952f070c2db4a9398ce2f92545c7430e9a2fd2541c0a700b129fe3ce87ad17e129ee5f0861917a529de2ca81950b1d29ce089835e94df25ac30c89ec94a300745284a6b9caa299e3d68b6e94c7011c0228726945308045144a5f8e9a209a52ec3891655295e1098c7694ab1cac5ab4a5181d2291e1a7834d05ba08d2520c5d7147f1d8441e4a37864a0da4109833a945f175c516c76d107928ae0ec8375080928a616b8232944f221479740239526008a511ca7b1455287653b8a28941f2a6c51349ed9506288a4f4ca971439277654f8a0e93a32a3c4f649cf94e627a24e5ca6b13b926d653189d093632a2c4e749af950e272a4d3ca671369269653789b092d729fc4d7409b94be269a020ca5d134900be0178040806f295c01b4025804a25aa02cc02f00b10156017805480af00bc02b404f813e013a026c09f0099014604f8050809f00e4027404d80720132028c03900a1006e00d809a8033006404d4017802e026a011cadb004528ae561802294532afc0114a2795c6008a511cacb0045287656f8022941f2b9c01149ed95ae008a4f4cabb00452776559802293a32aac01149cf95a6008a4e5cacf004526d6557802293632adc01149af958e008a4d3caa700452696552802281230244011408f811e008a023c047004501160228022808301040114037806e008a4b5ca550045024e04980228087010c011406b92d601aa007c96b001d23c64b588f0918725ac46148e792d6239a043c9dd010d22ae4ee88aa934327744d848cb941e232a456ca0f1159229e50788a6933b283c4d7497d941e2682197ca2f065d228e51788a2923b28bc48e48ed945e23b2471ca2f11c5230651788c092f729044ce491b9482246a470ca4111c115c651f8570926b28fc49a4921947e248248bca37122d25e65238eb892cb291c4e84961948e258248aca5112291466528851891b3294446c494d94a2273a483c979120d06c64bc81b0919f25e4467494392f2259247ec97911f9) (ReplayFast.packedGroup 6 0x331c1de8bbd18fe2fe41928f2312c62c945728a9d1d463eac19e82091192233406488e3127a165c210844710522ea45198a390ea2265482e80db206e012c24c8413082225e282ec0b1016a0eac4bc82eb2081416e31a88ad13ad4166663833ca0af176c41d50558032269a829c995092927a600c89e8a0a325841d34fe7864a0ef47f3504f90522b727f3cf1b1492290c4a983a11fcd413678d8c2f1e2d3dce7b980daa097293445d86a69f7318b47dc5049815e15ac2d150478192164a822c5330d55410e2e085db166541063c882aea07f00a40138005025140f64288bb4a077255c68c8128a073111c2c750379d463eac81ac209187940ce2b580b70b4540c6220858ea05f0c947d5833d115a02c44828158a05b2144603502b998e3f42814c11b17da2d84813c3690c5239545248d0d12a626ec5928ae5153a0c941de88291d463fb47d5833d14ae30541038209019e03545fc8b451f922f3c2af8df7122e108420786ff113a1db4462902588562ea2811c51d101d40861928a491486254c1d083a7064a3fb419e80cf02b1313e2b28c4ea03f27fc48645158a2a167a80ac8d1202a30ca80ec0d30259406e0ec8b2aa03310b424c50178eba353a80ac8c5084e227a809c9571a3232fc4aa899518b20354025842d200a35fc350849ca023108437f42bb84060aea807c5cf061540362258700a017157c5e749039206241445188ad0c4e109a804c25b08fa3fa2803c09f014609e2802c42d0e9215f440d8c72a0070b9c1778270a003103c4bc4f519a62347c19282130e8e15e47a844278ac6109c2be4fff88421c027fec5cb1ed93fee3b688369ff3178c7b64ff78b9613027fac3891fe71d9c41c4ff18abe168a7f7c3b103a20ffa7f6c32507763fae06b833c9fd3006c00b80449fcf0cf40b983a69fcb012c13b4fe3816205627f0c04b09393f7e3a986fc98ff084c3a38c7f1d45046e08d8fdd908e305a31cc06b13b218e208dc11b16f5266e23a899a9fb718747a64fd78fa61c7a08dc11b17d93f563aa86fa83fb10842c0411b83fa046c54e8ae5164a2d845de8bdf0ac218547ea8c1506e220a45198cb11a6215f47eb8bf91b5e3f662108c249faf084c7a84fd5977a18542b08b61064a3f245a2836f1f9f03547e74fd3883216ea7e8c3711f570c947d54579867e206c2bc86f69f9f36844e0895907620cf27e6c209041e371a65bc0d5196e36827e5c5630aca227262bc5610c2a315a7e4c5cf0b3907f60fe8bec9f8f15bc4514fc58f362f62743c5c1106d2b5e5888ad118850ee610983b884c71d445ce41fd84c6046c60b8bdf16f607f433186670cd23d9c1928bf916c2084c3698ad7182a17046378837107616cc07c872906ce114c1dc88f513f63f143b9876118223a1c6014fc590762d845d4836707122d147e1c04b1c6b07640954ad797f21b4c1928b6104262c945728a9d159e0dc44138a33147234c41dc8c8b0676170c2df87a50f4e0eec5a28ba9118a012c56b88d105c609d20fecb7b182e2d845fc81fd182a38d47b34fc194563ede1c48b449c6b170441b8e3517521dcc7aa4e358b8220dc71a8c030eb63d563cd8c109c6b20dc394883b06ce2c945728a9d1c6a3d544fb4e3584260c9436983b913f6278437b84210b2a163c0648613067e253c4a689151d6e1c2c38887cb0f16090430287c912a10ee668f8d310dee38d419f41fd864a2fe45b08213164a2b9454e8573159e0dc44138a33147228ec68f8d3111760cfc19d8f67075e0eec1dc86d31f7e25e437b87a50ade219446488c51146184c471898305561a8c35380db086207f429981cf047e2342131c26317d91b8e2e1830b821a16d2131c6e30cc6098c08d8c15153a2b945928b61182e2f7c5bd884506e2199c3348c0b06163a3c601873b104e28cc7db8a3886170c945b08371164a2b9454e8ba90ea220a45198a391a6239cc4ca8fb718063efc1858c110ea63ef2185cb6117521d445928ae5153a1b942b9859b0a7a0c2c3e188d1115225fc4c68469092a1e7c21a4fbf8dbe0c462b6897886171d441928371100e0c44185879f11a225fc4628f1d077609ac19d4fb793fe0c9436c89790ade15b47b2870d0f96235445182ab041207f27b2c243048230d2371c263023630545f68b61182e2f7c5bd884506e20c946058f6518061cec36c8827146625e42b7856d0dc53e8e5198d311f791b8e60a8b6106e2300c39d8827146634c419286e3088e16fc2ca80c9184a0cfa371cc1516c20dc4601873b104e28ec45d8a331a6234345d4832506e22c945728a9d0ae60ec46d78fa3067a08245a2889d0b86237c37180db0c26075c3534f65908a302c5b0837117be2fb47b28fb71752380c5198d3117da2d846058f651f7b1bf47d6c2071b5d3d961928371164a2a7437285730e521d4c3ab882718222ea45198a39147638ac29e8d31132a22ec309861b0c2e1b8c2e18b4500963eb47b24fbb8c2e3ee629c86a29f6f3a3c1d18d4f0a5a070c3494f0f932a3c3a7dac4210df53ece6c885569f630c541fe46e38dc6164a7d7c10d06bd3eb64c287a100d53eae1dc820f0675092613c827703d609227b2c6a30c2e3c7273ac98712fd098e08d8263182d285618a8a2a84c7170441b876d0eaa1d9c39482630cc616cc2298bed16c230446018ba9108a14f460586d90f7e1c2c63a8a151ce9)))) (q (q (q (ReplayFast.packedGroup 6 0x40a44ef896d0d461a9c1fe85370a7607441f28c42a0530c944a68601122a180c20a815509ce40da7bfc36907623a8c1048325067a0c542b7856d206e229c29d88e50d46036c4f588b914553d4618a85970b26111c2ed8ba9168a28ac3a789711326424231ccb61164a2b9454e8bed182a0dc431c8bbd1f0a28cc7bf8f5117f1409e35181a30d593dfe31c8bed16c230547c28a31146634c46588bbd182e2d84814902706e22c945728a9d064a21146059083019e3dfc84489150afa1b8436f86d90842228c60186fb11921d5c81250898ac2432a841c33f040e42227bfc5771efe1b8448a50418ac215f27bfc6270aee232448a86df1145355630a90ca8c732d8460a8371182e20a45198a3b147a34c468c88b90c72198c84183b116c230541b88daf17da04640ec8f2b14560e4c1f1826b1eee04aa63fc8471d7118e65f68b61182a0dc460b8829146634c42b98ae5153a18e45a2904118fe2f7c6aa8bce98ff170c5b08c1506e20ec463f8bf9064a0cf406488290b26165451d8613088e22ec54186a7039204340a14d5587620dc41928d550ace28cc51889151a6225944928daf067a42042cf82092092104c7bf5041968a0dc41d8832521aa170c82080c9067a317c7c250d587620dc41928f2313c62d142b98ae5153a2fb45e78d55146628c469889251b5e0cf410480c9209241042ec8ba921a2036c46f889d21a7115485e50d183ae05fc353463986e20ec463f8bf9164a2b9454e8325187e38540ec9027146628e45188a3b147a34c44ca89251a3222ec45c8daf067a36c435583ff1456032406584eb07ca0f9c136826b0c7240dc84a812b0ada23ac6198ecf0205433e22390cd8b7e163a865c84717bd4246210844721222ea2841cb45108e420a7c4c2e504ed18e63098573164a2a7431c84ef09d6165c7f08f88a08319142c94f6797f21e6c7b341fb83f64102864c5e31459431e3d68be0a18b14f45a5503d976e1e7481e50c38dfa1c043b6844a985f30bc72a50c18ee620f285fc36f1b2942f62b4859ea1771eb459c50b988ba169a85bc619216b395472286a2a167186472a4adb814a2b6a858c925131d42be3d68b9ca15b1eb45f750ab8eaa20f2854c3890201429e07c8ff0a14b114c851c55f0b3d42863b08d4ea13f04342e78148947f178c51f4e43821a173c721509d8bc61d8484dc389107942662e58c38a12f25344ef509586de36c47d588c69f370ec47cd50938a3a1562848c53d1fc1423e2eb9038a11b148c26d508b8c524132844cfff0b0a16043138fcca10f081c7ef50818c364202842c3b11e55420e3718eb8a103053c301507f899e182283ec04b093141ee35584eb0d4d41e612e8726a0ef03e4094507584ae0d72839c187018600c2838c32507623cac1d3896112dd3dc601f80391ee22ae2837c6e316013c561928f14a0db1d5c6a74f1587763c52834c3b1074d41864238ae09b630c941dd8db0a0bf23dc4f1502b908e304a814c3711052317c7f6502786e240aa05bc0b716f53f9e299845909353c461db81d907fd272e5798017003600644e54aa790521046519811b99da338205bc11b016e2d847888bbd08222d847888bbd15a6395452688bb149234344c9895317da295c5fc8829182a2a9c7bc8fe39c122d12553c6631d723f242e08e870b661ca43b6876708a62a9a788d02717d938c63148f108ddf231c46489830ddd1a6e0c8814a816f40a45b08bbd016e10461b8836f20be305205bd029177a2d845928a9d17da17bc192811b077a10447f38c47182a1a6c4aa894f12ae256462c89950742346452783a7074a3954164862d115a241405b8f79168a38c42eb8ba9009604ac09481cf1fc502de0d280b702b11a6e5de8c47182a0ef434d8a4f11723cac5de905f9ef22d1234dc3bd064a0cf40648fe7164a2b9454e8e550c2618b475485930b2e2f3c2ed85d708422d145d480cb009640dc2b484550d363eac466893d1d46082419283a7074a40bc04081a920823502623ccc7188e41366d38e54988f0ef4192833d01923eac5de8c7f17f23f9c5928a9d0c2618b479185971192258c22388e3074e20a45d4902f016228ec0d2819d01b63464025812a882340a45de8b6117da17bc192811b077a417460a905f1492290c526895313260e8445d833d14ae2fe47bc8b45188e41342084c478c5a311a208c32512a60cf45a280cb16c23a8c1048fab13262c945728a9d20c2233481b83ab127a0bac15786df122e15a42088bcf1d0e1ca43b68767154f2a9c6084c4781922ef462385d7175214e46a24c478b2a10842238ba9009614e4623505f977a2d8482e8c150bde0ef472a8f1b0c5a417c4aa894f12ae31644ca89251a3241a43d5906b90a2302a834cbbd164a2b9454e88c71192260c7bc8b451c6235ec2eb8ba9009641a41f286efa0ca30cc299845920ce167c24d86ef081a10d2834c1ab034204aa833c53308b2125a832c1af0cd630ca718c6130b26163c71880c908422ea40258d7f0d42311e623849c9c63163c21090391eda2fe47188c02a0c71b4439886f6a0bf184c5928ae5153a0c947518fab067a082446680c9127a3aa42c98597179e176c2eb8421168a2ea4065804b206e15a422a905f20c20eac34dc9631326336424b869b0b3d41860d3902ea0bf0bac15790410f26242449f505d9b4e395478d86130c5a) (ReplayFast.packedGroup 6 0x451e22e873d00961c4449dc93b0935451623084631869450e1ea83d700f145062b08fa6a27f157c06a913d937e160289dc419090d44e61098b60a26f0c543a68806a26b0f240e98404a267207419d51318372078a4f6cb0b0032005c4f64c3b841a30ea897c6d7064e25e2896c38306b9449e01f9126a25717042d95127918e449a894c3bd0c3e0cf465a857ea24f144c892c1af1865448e2b484550b49448612a83870539447e0658329067944761e2836b12a627c41a1833b01a2032c40e83270dee1edc3dc8425187934062c98595032e3402620c6d91881446e3a38826a233110c86651178032006c02151158ed232a2889c23d22231f4c390510f8b6e44362948d72a2171cec41351098ece1bea883c2d90df932ae6559062a20b108470b51038892385a880c0a5013e127457c50ff8ac2180a87ec0c10061276e44689daa1f7035461f90f998be0cf287bc1ed058e0aba87ac73f16a943ce0f88218a1e31d2c41250ef81f243b62af85a321d73814414503b9f4a31da000c029004e000464e903b14c143a63ce8c06a1cf184c72a50e5812e045a73dc7511cf5438e65f893ea1c30c341fe4d9586d6365286fcea90b2a193486ec4a30832113286dc79b178d436665a8580a1af17747fd50d58d0219f47f450b98cfa16ca84fc42101921602848c039007a2b341098274a11302940518806a10702a40568e910d9541c68038213161941960c686ce8d13419405480ad0d121b3a832c0a9015a1b3282ec5d120a7193c2c9504d807e00ec2d24fc18ba23f02817c06b136540a6304860102aa053c30e8c3ca04b1724185502187623ec27e0c64f207130e62e28c38809301245bd4fb78e16206c2cf4e9f8eb620f2623c7b514ba1ecc4624a5d8c5e240e1df885c8ddf33644dd8e9f1fe10b9e17382ef04ed1a765958a5d219114ee1ba81d9080502de36e82410e1901662c7841b09ee1132024c0b716c201241b4805887f31eb45fc405996c201645fc8a5712b2293c72a8aaf10a22b4a02ccb610a7630545f6805912aa253c4ab89591a6226544928d19149e25bc72a8f1b0c262fb43148bbd10b22c9c54f83f9168a176c34e858f01c603b4220844913ba01e411386fd0d3f1d9c44a43f98c262fb43148bbd211e2ea431683bd16c22c945728a9d00960fe46bd8f1114560f941f3830f0ddd0fe63098bed0c522ef48478ba90d3a03240ec8d7e80b32d8429d8c1517da1a7c5de86291caa292419283bd16c242fc5a28c77040e0164331902913760c9419e80cf1fda2c945728a9d0afa245c210840f0dfe40dc3b6902480b32a745b08c77041218a472a8a4913763fb45928fab15ca0ef4192833d019e240c52788b9217e2d1406490b518fe07441fc83fd00b20f942f190150a662ea21fcca43129a29244dd830907f2405481085050ac21802504cff1179d1a7e5048b610a76305463b8207077a0c9431c8ba90ae621645928ae5153a2fb444a87670d3e176c6bd8b450cca19b43358f1703b2311c31685391caa39143564c47a12a40bc61983e520e11a7e63b8207077a0c9419e80c90c722ea45b08b2515ca2a745f6869d0b2a39542108a49149e264c45c8059061209b41358499093a144c34f853907fe0f9c61990951f6e20f2504c859112a1fec5b0853b182a31dc10383bd064a0cf431c8ba90ae63eac3728b2515ca2a745f68c470bb635ec5a28f170196076463f862d119a40dc504856908aa35047a8c6df0f7531fe8258e54988f03241de8b61164a2b9454e8bed0d3a395485a8a4d149e14e429988bb117243443538059118e07441848c328d3b184c2c946398eda32a229dc371209a2fb41b8908b0c324174623404996c22c945728a9d17da02dc60b8639111230441d88369062a14ec34e8bf9042628dc3a189551a62322c4b7827904e228ac2028fc107fa01241768b450392075c84f8bcf0f5e1ec446390648d3b2fb429d8b611112304418a836907621a74698896f145610147e08b4503924324541909f18fd1a765b0836907623a8c1048207064a0cf40648fab17da14ec4448c111ea22ef47f690bf019e2d1434e89711326414c37e88310eda2a0c08685cf028d414e5f68bcf0dfa1c04394876d0eaa10845d48e71180540a62af900f179d1a765b08315164a2b9454e840507fa01640d1869d0d3e0f942f185cf17522f3c3a7866b20ca4054463889f137a10ac22a90529ea3198c5b0831517da3d443228eb90b8216cc02c859508a625c4210844713262ea429e874f092914ee5b0888918220c541b483b10a762fe41098a370e8625546988c8b12de09c47e083fd1eff08f473f4ef39182232229dcb611112304418a8369076214ec5de8ef312aa253c6988e73124a25bc51584051f822d140e490c915062ea429e874f100e1ef484f8bcf0abe167c229845d1f1e300a779cb6106d20ec47518207064a0cf4064853b177a42fc5a2888918220c5437e882f10621db402c8a83175225d40a5853d11763bca02ccb61164e28ac2028fc1168a07240a590c900b114ee5b0888918220c541b483b10a76253c698892512de28ac2028fc1168a07242ed90c9107a2a0c5d487550292300c07c810d21722f3a29dc57316c22224608831506d20ec45928ae5153a0c9419e80c91ea2184c3228bdf0a76075c868840513bf22e44f5453b86d23eac18a83b11efe)) (q (ReplayFast.packedGroup 6 0x7de044808b011a07dc4b58dd91d0949e63a78c8d80960dd464641f79b82157c5758dd91646027452d8b27110e221458d8b1f0f5a386c1bc8b0f146628c46628cb119da259449280cd01a615f48d48ce123e613c4169806b115a07dc4c289050866055c2058606a4b328cc65892529b832c0c6e08b1f24b2221459352779376494a939c61f1d2703546f5cd971b9f358c8d34dc195d6370458783791606373c7488b031bb22c8c05680a90116022404686c70b8a2bec3a2842d105a28cc6588deb12d6393630f90409bd737647268b229b833a4458180ad015237042e286c71b9f19fc5934dc195f62bac6f592730112022c0468dc11b9e25aa6e0cdd9164607de2b0861f105233145198a39146203546588ced19162bcc2be91a9084210ac21182d30df61c046e08729040e08bc577804b04ea07dc0fa89149bd70ebc6ec8b2301160224037806d011a37ac4148a3319da46a4749896aa4eb081c13a527395d60d9c1b9837b15e6329c57743c7878e0ff2613c759184d49c618a84049f3f1cd47cf526f869e0304763526d86e643ec66ec0d519b949ae16683fc85170d94145835e98c3209463086f69b6f191451a4cd19b6e3342934c1cd07fd259e4b38824a4cf3244414502fa05e1502932c9ab0a81498e0458089011a18a430f8b0b0cf225aa930c55f1c71497e4928d9ea4bb0324096525b8e6a38e292cc5c70d11420e581867f2105495e1c08148a4ab11fc38f52539f6a15f2928c6290c2a2c8c423896aa49f03bc2c9524d8dee207419f513b897e44ec260524b8eea49261c38838a48f0d848de835ea48b06542ae9243803e03d21e8c34b079f0f3c1e88078942722a450952418ec632ba1dfc85d0f660efc4624fb798ea24947db523f871a0e3c02a523d8bca015425d523b8b82163a7e3c56d1f8d48e63088855036606140b352378fba19f429752358ac230b2919c5550ba21b12918c75f245f094c390522d8c764542915c06b14161eea914c6eb226525f6267897d120926d657580190036005c4da522783ae18ac35352258382045a911c193006148863df8b72a28712cc2ae43138626310a85ec409217900460089142a1ab004486a51178022445a680c0111a01402600890089fd300447f44d6580223592048c0110121023e008808e8087004402140938022024a022c01100892aee0088aba808f00440234a638022298a32cc0110cb1195600886549d8f0044763464980221922625c011189501e600880789bf302b40548df8a43f0b6c190517386f245ca90ec18902cd486e36c8916a43310b473551258a12449290bc34d06a20e3411a4c3b885e10a461d52138da208448019212a42b169428985a2a4273d946198271059a231a801c24320061c32908c1c90d950846108820b1879483e1068327067d48363b991fa9edb17747b6520b92ce160265dc0d51975482608a835ea40f0e1c3ba8840985f30bc63b52059356480e0258fe1235e1262900c75f1aad32ee3a4842d19762a3a8ffc7bd116947f644591fb8bba20da1e0c3c1042a0d0a8fcc45d23ef159c332859ea3eb03e41b248a191420fa28f9c0fd23e506c60a983e7036147ce3388ff0a3e30c3c1088270953f10b483e401180222a7a8eec04b23b9233e0e980d3119d47be08a8364a39f0c948e751ed879a03441a151eb8c3e39aa547c213151e207463951e9884a1b5437b51e78a6212ea695c0f91a55479611e829ca3c7153440751e183b2049a8efc8bd0099477622b8498a3b70b3413c51d98c52463440f8da0a3af1a9c8eace451b2d474e07c8d70a3a3210c50751cf909e26928e6c5670cca168a8e5c6291bed44863b19120a393157c2d251c784aa3b748e18296a38b1b6c36e88a2a3870bdc19051c1821a172469451bf83c61b328dec30104bd46ee181825ea37333b44b751b784be0d928dac37f069d46ce491824685c70bb417151b183ea07ac19d42e385c60ff28d7c5070a8546b635685090a8146ae2118c3ca353187c42e51a78ac2187c2bf51a5862a468e29e8806a3430f0419d82cb85960ff28cfc6291ca946762e18594a33718a46cb51998ebe1c82779cef30099465e48e8218a32b37f44b75035841e40d27f5c3c31fd5464e4148d0507fd46463b1883ca31f0f1487d518d878a0354314918b867a254c86cca491b2d41163359044937f03544df8da2a027283c42489a49c0b03548094a8f84261d2486c4a878c262172379c0b102ad00d641480339c0a169200ac93f104225e465f89591466160419f86f31055004e2b080d52251004600880150026212c5478843141e00d401987010f462a1a8c4c91514613fbe1f38feea30f15842bf5185880605e41fe5183892616128c0c4e909d637da8bfd17f07fe05ec0bb8deea2ff06040be8deea2fb08541e0833aa2f719142cb51798af60cfa8bbc7d3202d45d665889790dd215f28b9c1d907fe25c46868e1aa2e30ab44ba516f8daa1b5c44e50138426404c19f50d9885a31cc19f881b21b145b62e7916b872220ea8b4c31504e1459e365882f0d8d459622e8e40a2c7052c0a381b503c9398e2af8e62a2c31e6c0115093897a424c260515f83b226e46d1515d8db235028adc7ad0045456606b9157885e10a461e5155922a290a8a9c1b903c945462de8592a29f0e3c8a6c0ef0699452e1d78350a2931694522ca450e21) (ReplayFast.packedGroup 6 0x2c6c3ab8b130ee22bbc0388f37185228cc05480a700de01b4344810d0b9a2bfc0a180c901ee027400e842104661c0204dc09b256902b647e89c08137026c57f8a13161e1bf410380ad15d607dc5858629011a022c0448071139622cc6d48b1e9167369457d8a13161e09a61c490c8815b0234045808900e2272c1e281f716160dac06a8343196a476204ecd3119620234045808900e2272c0fb8b0b1546027452d85810b0a207c313862b1f9a0cfa055cda515f6284c58780ad014e023422386890bb24a4a038c07104d22c7c958807106ce369457d8a13161e02ac053822f0ee20a82344ce911b4a2bec50990cf161d179e064834c8137284c5878da51c9d01c65098b0f1b4a2bec0fb8b0b04d22c7c038844701362c8c37d87290ee21da44168aef163628cc51e83150f3a33b445c8b1710a62bdc1db8ce114564a7c575409b94262c3c6d28afb088e07dc5858b1f1b6e1bec39487710ed24a744168aef16362bac51e831503b222e420283af10ca210c44b407180e22c8c57f81f7161618a41348b1f14262c3c04d86fb0842330c0fb8b0b0c52022c044808d196233b42be8ce10ac21a2204dcda515f6284c58787290ed220b458d8a330f3a33b458b8ce11cf901c61348b1f15fe284c5878da515f6374c39487710ed21d5c4168aef163628cc51e8315196222e46e68071013636fc84f870081372c0c1348b1f0e5220b451e88b9146224945098b0f1b4a2bec3ab8b130ee22bbc3b48b1b062a022c37c822904be179c1c092471c1a026a2f3cb0303ee2c2c57585e70a7622cc1f18e97a3ea169204dc34d06ba0ebc1f183fc80e337341348b1f15de07dc5858a13161e369457d808b01120234038884712d61854662857d019210846df8229013611b420f884509b936fe0fb8b0b069e0d441c083af14562baa04dc08b0112026c12f8849022636fc1b24dd384d22c7c57f81f71616284c587808b011202346e6884712d6185492c882884d3284c5878da515f607dc58582690eda0e0c57f88391b1a43245818aeb03b2374c4f189bb24a23a5c591525194262c3c0fb8b0b1d2b18a47da8df69c5b00741148ec69ba707dc585808b011202346e992510d4d374e0fb8dd3161536969548da5163e3a547164d2b91ee24b40958d2b04e94afe0648dd987060d326d2cdd9255207dc05680ab10464afc3948da51126206295fcb27104a28cc67681f716163764591808b01120234426884f12d62bdc95ec61919c1369695480ad01561ca439c8da49b7707446dd4e2d942638b295dc0cb067d4ae63d48c42a56f012c1ba8278a4f707dc585808b0112023493d52a9a5522c6a95acdd9164549ee332927aa5670fbc1ae52b186ee2bba957c10d07020d82956c01d00614aae763926f003a491a954cdd916461e7458b884b164d4a9e07792a587160d3a951c5db25430e4441e46898d122bda706c0ad014e03e40998e0d0b494a7e0fb8b0b0c2618a457f929d81de165a94dc24d06b94a6600e80f6a52f0ffc20282e5062d4a561ff8405118e0b944a38316a527121c25c4a13964e210c5918a13164d38f600e81ff1d8d284e3d18e3c8fa3284c3e8529181920ebc1a64d598fb63562947c0f919c54a3600f8030a5171d6c38f52898e92012c1ba81d9062a14f435589e3125a264c13c86f51fc14a1e4228894a50b176c74f527f9a620d0a931c2cd05a61012841c4f309da1ab272ec2d1118939661c0834a9b0b1b443864c4586d6476251ac1ff0469234e20e848083ef07dc593487982f60ffa0fbcdd9164607dc4438e5c8d1321544b541f7815a02a451a86cb03ee19e459341f783ee2bfc34485bd1606174c58f85d115f6175457580ad015228d4365866301160224046896b0ace311458d88d30e9628e45188c8b124a367c589887904aa2bbc1bd8d8490f307dc57f86890b7a02b40548a350d96023404486970baa2bac581808b12d6159c33185d3163e311458d88d3146224942cf84530ba22bec6cf8b130b4603e4393887906c9361611e825515de012c7074c4583ee2bfc34485bd16060224045808d12d6159c6ec8b23015a02a451a86cb0d2e174c58f85d115f6198c6c28825146224946224a3583ee2bfc31d8a349b0b02b40558d849ca706ac6214e338abe39aa700c3c91bf318cc42e4dc18c6210ac2be41f783ee2c9a6d6c75521350c4e18683129b571694229872683ef07dc4438b1b1bb239645914af38cfe1b1a0fbcdd91646397405680ab1b5a02b4055881503ee1a242ef8afb210611746d587290bc22c7c2af80ad0152029c3de8e531bfe1c2c33189fb140227fc3658cb1128228e430985a5105615fc07c8367019205020fbcaeb1c6607dc70d8b1e83ef2c9c0fb86891b82157c5758dd9164602b4054808b0112023474885dd0d9637e457d866324c625ac70089c51b3e168c58980f924fe29244dd857d1b4610b45798b0f25070e0c940c755107149fe6cb8ce115e62bdc1f78cfc9c03157c6588ced0afe15f48d48421085a0ebc58786fb106a3802745d175086538ce5198b2703ee02b40548e331d161b2a719cced164e376459192631c6531166cf8c45162549f63ab8fb491a7209439488d29ba3081c496827883ef376459181f70c3e374228bc0d50685145628b8514a4f721344b54e8584520d420fbc1f71636221c59348d39052209446987331625))) (q (q (ReplayFast.packedGroup 6 0x305a9c0cbf926ff1eb460b537d88f61c9a9bdcf8b0df249ba9bad37518214de6261841ea6ef1adc35a8814a3b7005c00d89dc85970b2c8ed501d83a640729bad37118154dce08985baa6e31e6c5fc47e78fd21f9c6df536f8fba1f7c6df536d860e20529b5c55326d300444325367923a23229b2ccef23514d8e3ce8b58a6c31a3c08a871d0b754d7e1d78c8ea6bb1e8c5f7535b86fe3b729acc47b08fa005c0234ca384b600643f68ca2a6af063c0f14a238036005c00c8a22a6ab16ec23e808aa6a7097480485baa6a302bc081534f876a2b6a9a6c6191c8d4d2e268852f09f6107a9a4c74d16ad34563a68d1525fd4d1e1db8f11260225ba8d7c499235e127277acdbf0226095c77a804286430a7c14e82d9064132d61bf8cb4a68b01e4224858ea68301d40c69340a6870f7c03a818f032e4d0607986c6a67f3b1c07a807304694cf63d18ba0a6770dec025882d1a3604a299cc8fd149d4cde1bd804b19ad4cd65d0879d17454cce390825d01194cc69938bcca65f147423f532d863e3b52995c5d52562164a994c229069d4c9e9848bc6a64b1fb43f78dbea64708c4380532195c616ea98fcc0316c22dec6598bf88067157c0198824a63b03ac1a6531b8c3e181a98cc32305bd4c5e2b0861519894c5609082e90bc61dfa989c3fd1a6a0cea988c7790bae4c3e1c3883ca61b0de459e51318d9e44c4362530b8bae1dcc74e4f538c2a10b47a98df2a6131e745e4530787e24c1612e835ca607077c1f98109038d4c066768c8ea5ff0c5429d4cdb946e1b4466d4f958e423e5439152fd84521c0297dc7a317854be63d68bc285730ae400c52f783920ffa968c6d925a14bd639387210eae11fa969c6d925a54bce12d824d0f054bc63ce8bc6a5df1d5c04652ed898a310a975c7ad17994ba60dd8364a5cf1e8c5e352e586ee2d3a935c45d1a810b3e169926a85970b3c16552e3a5c62d5439d8beea5c71cb43a38b56a47f2fdc3a38b5e80db01b491f43d180da0f4291ec06d247900460368010a1ab01b486a511780da445a680c06d1a01402603690089acb01b46b2401980da006200bc06d002d006e036801a95c701b4571465980da1962769c06d1da5195603686549b1701b46c5464980da1922636c06d18d90156036805480af01b402b4c6b80da31aa03cc06d00f14b862af918910514b7e3ae87dd25bb11cc39252db80da01c400b801b0032011c3924e1d870a387296cc06d0c8e190c03c52d7831e453296ac36d18514b4e192836d25a3462461452c7870203bc96350cb9086432a967c3851f5d4b361b5911e93d301b400d89e8a5971b2436684fd01e54b264478eb0879f01b41e752c7a29a0d3c962c2dd2587065c1ef505580da006c82a4b1f80da0d843918b1f0e414b063ce8bfaa56b116c299849aa56301b4326865100f14aa600e8c8907060304523529f8f622322949c06d0032005c00d89a4a4f7412407f80d911c223aa92cc523083a136249bc765126d494608983649597088c5655237812a0264918c47f2443007c08b4e05837638128ecc47d0a9a48da097c12f231f06340f1518d8ea61c828a2c745085a1252894c7570e41449623885b2a1f70edc8d446f38f3a2dca0d4c6070c0206a4379509f86322052814c6d318594086088808e9fd303cc3624fcd80922d8a7cfc30506b93d960e181c506bd3d6e16a831e9eb3171c2d94e9184ba1c8273ec7730bba12da737c7a316e5393e5c38213169138365c687ad170d381606281669ba71d042168e6e9b9b1eb45ba4dbf80da005c88b4db797662dc45f18c45167536965ba922116e1360e7188baf0c3e2f426b7c66d15d5353628d84f50ab1334680f8e40937307644dc8da0996b09441ae4c3b81aa0dac8f041e783ca079c0c68053028d2c9e51b8d3520412c8e03680190036005c5074b1f838231aa58dc30300e12c5e08a85b49627284c599407180da01c204dc09b17ed2c3e036868f15c6006400b804500860d92585c81b1eb12bfe1b78afe95df15845774abf86e643ea3f9c377157d1fc63f880990fe52c0e2b09028951f1d245474aff8e923812108c02b04212bee0158c3a95ef00fc8a24aef864a44a2575c03d1ec92b5e3df8f9e95471ce46684013864a004a531c379231d296e5448ad693f30de44fc4a1386d646324d8c4151eb5234e39a916491671f7c9184689814a4492164c7e50e4d0aee2de905283f70b240fd41f785f60aea055c52311a502a65fd879d17f9029e25e851d098102760368019002e006c4d8409b9ebe3022046cd6f011701b400b801b0032298a044c06d1a9901c600c8fe880df18a4679406d83ee2c2c5098b0f1b4a2bec04d876d163e1da458d875716261dc45778315011a022c044807113963cdc6148a3d117201b45758a2b078a4ad2036ca13161e369457d809b0eae1dc4038806f00da2bfc22380ab0e020084119406d94262c3c6d28afb01361db458f8b270ed22c6c3ab8b130ee20234045808900e2272c79b8c29146634c403684b30e02081c6d78d8280db01b45818a13161e369457d809b0eda2c7c59380710ed22c6c3b88f370eae2c4c6148a31124a02a4053809d0192050c07c927b1fe1027658181f71616284c5878da515f61db458f80710ed22c6c3b88f370eae2c4c6148a33196237bc31492b480db284c5878da515f6026c3b68b1f0ed2) (ReplayFast.packedGroup 6 0x1efc6ff4a09860219d4a228c89283d01be9f8884d07ea0c04182809900de2824a32872728f52826037884d207e50449f883f5286a282425984a3087651842db4a098cea4fc41fa809905ee0c0437c8a091b6604341b04db380ae0a5ca0f4a098cea0d5c5048385283d28261c985ed0eb235cc2db406f909a40fc331941127e20fd417b8301060a0264a1a86f90e5201bc916838106c203e460a8db3124a28245de522da7e20fd418283010132519439386950c1e1be4210872920a20d9c1ab837f245a12cc2588769087622440489131275b0394063522d982a209c51c899517522d845a28bcf1806117483e406f87c619d4957945711262054828836706fe01bc5f58c1316be2d0c68a8c0ea0a349bc1b0406f87c61084394836706ae0dfc03784b3094616da037c5ed0b6e114ca3c8bbd17262fb41db806ea07f4fc442683f501323a94a0882f705fa0c0418294350df20f8c21087290bde1844423942320a2164c2b98441088e1124a2e8091018a05841b0807906ce0b0c16f83db19820e0491685eb0d32305460b83af105a28cc51c8a3b147a33b44ca8d191172384c88084f314c221e482d4a61a07e2982916c4210e5248b42dd945b08a651e44168a39132a51dc9d68ba6a8f32e945f48b5d181a2d0402592ff22e212629f8c0971d4a50ca828c84d286a1be4a0883e307ea026418283011d4a18440a6942328f2007c062816106c251f4a32872720a2430c6449421106a20c427d86c4a0a30d9c37c84210e5251ec1a88381075e51240f1844b096612c43b486c728a64fc4416881f281a41445195069864a41a2a3ec3670df21ca42dd85b5094620d4225848128921d4c3ac8351072647049f4804916fe2e445c78b85078a01baa3cc3f501323a94308942305ee0c0418286f9012248e40b38419087610fc0c4872706a251e4a3d8767284203cc8b3547b977a2e4c6058bcf18062dec60a832506da1b6497054798b6616ec1ab810d00ae0a5ca3985c7283d51de60594758f3a3042a39d47117222eec6098b4316f20c941d88abe994b32945365471977a2e4c5bd8b45182a0c945314e4f9c9e2d8aa37c5bd28cd51b630894230b2551ae34394698036005c55d54678b6a16cc6df811308ee011aa32c4a328bd518e1c3883aa8c3044c048535da6ba2feaa2fc41908fd517675485db106a0d840628116a8b7515c40a882f112551661c5834ca8af12c427d8556a8ab0f6c16f54238186508aa29d0e91825511604a8099288a16b434a5451909a4ff2a27cb9116f228dc5af544d896213ec228544b840e3182a24c07500ee0f7aa23c3c516dd16ae2d5847ea88b0d5c44a883aa8870adc10254319bb62d82a08d41128821be4a1888511d4951064289435909a50d2a1fcc17287b50dc5fc543b8f46302aa1ccc17286f1eb46085435908e4ff2a18d431286707140de8610a863006404482fd040950be1f983f1003150b604b809907e950ae5c89429970e509e3d18b8aa84b01247065423830e059aa10c76f283f01245c94ddf979e300c6ef8ba898f70c9463d541d96e22da45b988d316c9506e1a583510702463a784cbb51e122edaa0cd2f11799482e905882481ef051c0a4818d01ed505e36c870ca82b2edc2af8bc8a8271e745f2541190aa026404b884d07e9503e9f88049281b2e042af8b7ea817008400e861102ce01d422594098966128c2d9540780923b12a02c851108e4f9a9f7d3ef1761500e37b87a316e6084c5ac5401980e2fd43d18c12a7ff3cdc41653fd955e305a9fdc34b06a20e0407a53f9871a0d2a9fbc0f906c12ade55b8b3ca7eb2ff422e8ba29d4f3a9c5f886d917dd4fce9f98bcea1d343a460653f1982e4c9c9f890e9104a28cc65893f397da472c5de53f1976e30345f386291cd54fbe3148be0a7db1b4c63053eb8f362eda9f4cb790de71bcc5ba53e794fe026a9f2c79b17ed4f8e5fa8c0d0f5a304a9f0c4af27bf13ec22553dda31e1b1a8add15b135d35b63ad8d6ca7b7052c7988a82a7b3084c1b48274a7971cb49e58d84a7af073c35381ad02554f5612193d38f961c329e8c85117bd476e00c91daa79f13ec27f86ce99a31b6466850598b2e032482c53cd9bee15f42b08bbe89eb10dc25d84f5083d4f2e648882a9aeb15546ba53c9865a24529e3c1110b754f163ac8d48a787108465953c1845e4efe3ac86fca77b170c92753bb8b864674077859309fe1964008822b06a54ee62d985b508fa042c6df4ef383ae0764779496990f6210c44c43e992d20fa28cec0ef23394ede3ac87209eeb053c7ba53b586ee3ec29d9c68f0d1a01c297dd2fb178d4ec643d938f06ca4d849a953af8d1e1a3443b8873158e022a9d6cb5f27572d0c6078aa517d54ea63ce8b8c958f09741b2938d0b622b1a9d3c35b0e4d4e9647f8156a747316437b51258b7e44929d0c25106c94e7e1f883f300354e6e2ca8a7700612b8e571825106c504ce2cb81330b1d1ade35b939aa73b0e149c9539b8d66163a9ccc76525b94e5e5dd8efd9dfa2ec29cad38b271a0fc443a93590e4d4c8600d847726414b763f692dc926f095449b539387e604241b151998fb64662975cbc925d62f0a7e2cbd31f8a2f5a9c8c47b008d4e3e08a9324a71b4e2c1b29251264a4df4021538b87e647ba581c42316054e261e283fea70f0e145418142a70b07645f653838f3a)) (q (ReplayFast.packedGroup 6 0x198c2d6922c8c1f1dbca8094eb0c1d54063b387550eda1ca4a1094ff06be38143088663245953fe4188389226153ee37c94fa8c1f183c2da54fd8abe4c9aa7dd4491bc553e65f78b57146e2dc2655c213195628daa7bc55f197132b66568a36a9e7503c5d954c1a9822f32a5ccc0f0c522f9aa07d4b91801099e423884d182a2134a20940f04ce1d4c3098729182e20945198ced10a217b2a07c84d04ce510437c8729281e1da43b5855d0b1a305431d861329e601244128b91146633b472954f38c260d441a783af06ce209c5198ced2915503ea07948d90a2514aa07c84d04ce184ca2086f90e52503c2ae87830b1a5232a70c72919e152368da94e11049503e8a186130df2108439484a3088e1dc4a07948d0b6653ae33a941ea9c328cc6768e53182d5236251914309fe52342d95455a8aa4fee20888249ca721741db8d9716c533561db83c516c51a860848dbe8bdb217475e879d19c22e32133c847109a5104a6d87530ed61da466a88510df201bc13385ed29da507c426944110a23354133806f0df2536c3b487530ed617b4a768729164a2a745728b93182a302c60b8c0316c22ea45f693bd0db20ddc5a2882503b2012c5198a39147628f43d487ab19da26544ff8d191172297495a93d50256394c78845ed88961a8433a86870902507c03a940b070217b4a2485b702264feaa05cfaf2555497e60b8bbd17da18a44128a33196233b42c294eb10b91a862258075207e502c3088e050b760d94240809904bd099e426944129b61d4c3b5876910a21084394925f29e630545c98c1718062d845d48bcf17da538422e8825076e0ddc5198a39147a33b44ca88b910ba125424c86a104ce1012a79c5ef0e5210843b487530ed653ca098c35d02620d92a79c6990ae653caa7ac5d5249d53ce5928a9d172630546058c1718062d845d48bcf08ba0edc1bb94e1104a28cc51c8a3d0f521eac67689951172217424c905b04ce05ec202525fa882536c3b4844b207e21343a9876b19aa214437c842124be52a65c98c151816300c5b08ba920162dec1928371144a28cc701525fa9520324a1186110cc6300c5de8ba9179e402c2c0925f136d53c62948480a9df20944528fe0a9db19d42de946d1d4a148c2d954eb875e53a60648350a9cf032409354e5a31e1b22062c0c50085538e1568a1e99ab21444269441012e3a94a6b94db0ed21d4c2408cd50ea6025c75294d700de0d9411e87690e52538660a8c0b1806209436c8a3913fe377aa6fcb91170a18a45bf54d78386535aa6ec9951fc1536e42694d990a24ddaa1ad4351829535e0dd8610a017402c5de54d586da2deaa69c37f069553461d281a702b1533e1668806a99b2cc450a8b4ca99749c45ab42af87560e9c17582aea99313cc81b54c78faa21eaa62cc9d14d1530e5d98bab1b3e2e52a60cbc10c522eaa10bd367042d52fe905817f1cd546268c48824a97b0c545aa50f9a1f2209aa5dc0c100853bc67788bb0a97318a45f154b7979a2eec5bc8cff168552d610f8204a9672e3472a8b74a9630594047515b8032456aa57c22b069552b66188be0a957149c75254a9a8920d42a53c3bd075552962db80c11575528ea118350a9432f346008d9f174d527e1af835d0086095c6df549d84ba0d9288bc017222e01c41b252e7a5ce2f32259c4b309621b12694c5bd1a51526e1098b78a933519442e87a31d79525e33b852ea8d70064a35406f90aa01ba8b9c1c11b7d01be428806ea287161c8a14cf199e22092037c06f0c1645caa4acb6116f642fc5a2549397da2ef45bd89b9168952463208078a91f2eec2af8bcca91b19d49638660a2e745cca43548987064fec1a783af01925224a45c85d182d522652489bb0b0a2ef2a43c84d290b211c9bb540781121c9a504ca090b7545ce8b9806f108e2134a20844108321be427f84210e521dac3b394070c26521435e86bf28fe3aac2dd81c107e952162d9947f982a503e70c945519c22eec7198bcca80f1984a0f92c7832a51fa8b9c06f281e21348b992c6a7532e2c9d48b90a58f19149bb5173909a01bca0794410df21ca43b587670c76163460a94070c8a18ec30983e3258e0d441d79172a90730245d38bcd1802234c607540fa8821be403784ff0e5215748a190c3094612c43b88769109a211ca075481809251565bf940d1cd5503e27f940f032a198403c88910d9a06dc8c783f506020bf417b82df07b603841028090a81f16cc27f8421281e190403c88910d9a06dc0f183f528fa0bf417b9454a81f1984a07947f832e0d4268ac3791a2951f61c0834ea8f71e744e854799c1a2e42a3ac1c1037a031c047546599c22e1a755c3051d55518644a8d36a2e720945198ced10ba2fac8b98b42a8bb1dcc9f3545b97762f347198c1280df21440375457879e0d42037c85500dd51162e99420a86b302c5d48c1118062a8c5e7541190ba18a479253f1a8ea305a9bbd477182d40fe27b841b089528260868113008617b420c85b28c1f3814308406f908e40fc9f8884d07ea0264a0882f705fa0c0418294350df201bc22084470892024450485930b56183c06383570b5a0414393869500ae4ddc14b85d30f05282607480e707b60b7c03c406fa07e198c9f8884d07ea50d4394806f0ece1d543b7876d141248b660b8f251b67302c5d48c11179e300c22e855f0db2) (ReplayFast.packedGroup 6 0x54f619b920aaa770ec41b683fcaa732e041928b68aa6f2e141928b6caa6b029405086acaa67029404f8b0108ba126aa98c3370b01240e31989029b8f16142be80d71b8d54be11594d2aa5b33b4a4c48bf917e26ac02691aeaa57013424e552999c22e22a93c19500f137b603588c7136630cc2a08decaa4b08f41ae552387da0fac4f455218142028c2015055802e4152a8fc5510a01547651d88bb03b2420aa8dc0f9024d546645c82ce90f328f445c8a3319da0f2443c885c9bf300fc01e8710878f0c3c1e343cd879a37e2a89c847180154460eb86ac830b06cc0c281e2aa1b15542e286c489ab21444238c1728ee1da45d4876b0ff621446058847182e30542f78f3300de1ca426a51c181f204aa26acb612a222dec60186d906ee209c5198ced19c2184c3d58701040e08c411491c1177a50242c795130b2e01e44ee834701de13549238f8b0b5e34a28e0cb6106ee209c5198ced19c213cc5188925147226546018ae5153a2c94700862900d623244d991c101f2491c1c08b4500964cdc8d78241084615d4a8688a2a3832fb454d8bcf23822d14025933b0af646baa88c3712a22209aa8bc0a9180154561bb83791651317e62f8daeaa2703a42cb5511984a28caa87c6330c622312082c105008554361968978aa171b6c3854c259a623092a04c0f1281153ee45489b329f530966128c76aa0b06b4a825509877a0c941d2550786e20dec5954f8984863e222d3c37b009603f44158a311476249468c85a72a0b068c09554fb8932126c2748542a9af074c621549186de04a2a3fd47f174d52267868d96a8ff2e543148b9aa8ab2e9c22e8bcca89b121420f54218fc221eaa04d2d90b2d427e6048e41181d27a600b89e89537157c72846618c7a5242305c381075e4532258c58f0b2e03bc2f5435384120c9c12088d8827b1d549f340ab909a211c037885127fa1d4c9bb406f908e2a6c25884ff00de02aca26851a81571ca4210806f153612c430984ff0c161144a04885510a25154a00406f908e213409e876f096213fc54d944d10aa02ac21d84190042007c37c860b00de10841a986610c824b1ca1046618c2601e4330948907b6427c1b2835d106220d41c48117012e516e0da92caa13f427c12f43539eb216cc3308835032a065c1a99420827b211c4268a9b10aa02ac37c860b09621ca4210861328fe007c20c85b328b604f460b545b94923434a7d413d8c26394c70992c706a204f407a5455a8aa516aa54cbaf0a7a2e52a51c6d11999527ea828be09537213454d54818db21c4254dc4b10c8a2a6c3075473876e2e4a54dc441153551363b3877308a148e65ad8c0f17e62e345ba8b3f04260dbc617521796fa2e145bf8e631711427e17d949e94131f8c84f460b8c1612c60378a9b003e008420d84191412214442394730c22215442694a3242e12c49f3841b003e1be4a10948129ae33f2258d23922ce3d6425884fb01e6513404c87550ede097c1b2835d071234a290bd4a32951059e0b39423243a01cc90b55058f462f92a81d50316f151ce426885528e62a6c4288a0900de541404c80952952541c34a93e70df21d543b794210706502aa83d3e7295210ec33a86630e521d541335505aa0a4f9c010876f0eaa097c8969420aa0b19dc33d801aaa072e9c5dd8b5f17ee2fac57f8b42a67b4cf45ce525fa4be2f92a54c44127cd528e42894878ece5142a39ca090ece5102504ca0922872144a434a099536450c423884d10a201bca398a090ed24ff2504c847109a214450493fca36f0dfc1a64a098836211c426802110aa184400f87290df211043a9876b141246dca40d21d2945282620c8021084201245c794df14125202a39d4411536106c8a18847109a2154308801f08321be422094a90b7616cca6b85c9243a508c1a89472a95301bc54d801f0042106c8a1885110aa1be421d84410ea61dac4268611236e4874a1194a8a36f0254a6b91b6a287211ca6d8a9b10aa2134428914327f9540608b8364a287108439486f9087611043a9876b2a02450ca0f55018cc619d4a768a3129f7209460a54ed924a2ea45e78c032016367aa54c351295153ae5b38213169952e60328246a93f0bd416f549b8abe367aa4bcb6f1cdf39bc5bc546d8a3e14b440a4f559eaa2fe2a22ce6f16dd510e18f8814a7bb526c5af5319a9722eda938cc0524e22d6254dc855153504ee09d813f265104f61a8813d0695497e3148bb4a45b510c00c5143a4be3052872d20b17752a6e4238a9a9b671e6c5c34d29a9ae045a54dc0ab0fe32134307c85127f9183604c8a9a8a3721449f340ab908e02aa133cdb3177902ae1338767109a183c05591430a3618eca10451b8c765182055c0ab0c1e099c426944504ce21343b3876f0c1e02ac37c844910a20f6c03785930c1a146ca0f8d29022a53b228dc7670eaa1fc43b694210906146a306c0ed01c60e240988079008a41d410193188a37164c224876d0ece41cc28d90e50c22525c33d918f0d9e20c41af80c1293d146e752860d012e146c9ee40ab8c1e099c3b687550ece1be4426806f0155439607980970a3e51b2055ccfd07060d3c2c580ef01d2214469b88950156535ca7681168157214430680ab1d4a16cc872460f84ce1db437c884d00de430c2ae903f00ea13ec42894fb0ece1db43aa87290c1e20d41af8e050c22))))) (q (q (q (ReplayFast.packedGroup 6 0x30cb0fc84d18293c9e2ef85551e4d587646288c9113a2474067833d06820da410c561b87ce41a2816c6d9205940ae5dc902b171d586606b862b0afd4dee06b857ea0572fa45e5855f2c1a40aa1dfc7b5077d3bd608a8ef48837106c9bd54ff906a53faae1c01d2b853bce0508ef2958f0fc456353378ea24cdaa51c72f2945558e3f78e90a7770e2c9dd531b8ac24c6a909c73124253dae3d895629bdb3dac6f656178ff64dda7a9c55f1ea54dee20c937a961700fc58545a78ea2169a779c0271de52b1e3f78ac6a6771d4499d5341832a4d029edd0c927b52c3e3468b0ea3bb1cf48ee56018dba58029eac6d927a94e1e9c381449be718546f95555870255521a9c6dd06a5529e19294a6a6071a1498156158e5a20aab09c67f204939f62aa8e7ca013097480456118c8a163a2d5c5290b5549162c69244ac1f231c4628c332c022272b06c3250c52455472a560b89e210cab04c3e703a2464ab03c0a101461012b02c66d2c07074435356018f8e091438655ff8f8e0b8c38655fd8f8a30caafdc0b1055d57e68aa8e528187211c06151e788a6479aa6dcefb00212bfe57f8bf8a01f206479485568fe30cf4aa2894e8187030ca4387f10b8e20dc44794da8fe31fc41c1900f2bf657e2807d5f91106403aafcd487018657e441b55fb909a2252807c0c3201e5736ae68bbcab43568439e873516b556865d1873716951fc64268c17109a2fb44268b93109a300ca4387f1018620f42e78d8d2bf621345de8629168a2ea467081d91492333cad08b61040e1cf41ba804b1a5557ee0619487107a57e62e795d5109a57365bd8c17172657345f655f59b2a2cdaaeac84d1779384e70995d4abe308bca694dd58ad63752a79c4ff0df522dea7988b71675497e3ce925e916f22dc72a55e99f6a4fcaa6cc88f2bcd030e06195e89adf1784a7640c39ade1fc4a4394d90706579cafb883d0186177435f95f4a9b32134af894d8abef178484d55f19ade521c447884d1eba21445e78c0317262ef42af83b7168a2dec1928d95129e245436c8c0aa9db0e444204d6fabd235bc6dcc84d180535be4268b930fe236e4af88851109a2ef45f68bcf290e157c3148ccf153a2c945d48c0b16c2338422e86d90e7a2924521921b137633644fe94ed065a472c64b8d6eabe321343f89487177a2fb45e786292be2394aafac611207e1beaaf9c933144157c652489bb1d2957be0b080c6a47b0e4441c4db9909a2e4ca4395ef2be2521c3f8884d2bde2ef41c1883d17da38b46678851248e03e43148b4503b233845248a4d243626ec66c88bb103e15f43568421179e14c46dc923cabe3178c1c7883cabdf21345c9884d290e0124ae985e32541486e524900b2436302aae9cbbd2ba62fb2af6c38f219157ae1c890c8abd3213460b55e7870620e2af2c4530a6212daaf1c1b503c557864258bb4abbf157c65dc36f197547964fe911d1aba081c8f255dd8f5a48e2aedca49122e3bf42af92faab230e0c5bc40c381860d341a794492b21030e061818701e957662e792a0abaf21445c555d5903e316c1a655d3982e2d145bd83251425574672995cf9ac63112ae6c32514262d12589ce531492245c2af8b12ab970dbc5a255c98da210b487155c789fa2062addc73d16a956265ad8b8d16ea56241b483252b7557161c192aaa90f211ca4355c38226491a57fcb7b17522d8457f8b44ab8301245c450e3a1c615f2adfd55d170d4eae5fe8851258137ee1f18dfaa2e3303c18a8beb16864eac8b88a2aa9c7538c24d501fa03e3332adec9bb0b0955f6abe8b42ab772f245db89bf167d56e63df8c0aab6f097c89655b58c76174c2c755b3a5fa491aa43c84d290d24ee49d870aa90f305c428948728ed56c63ce8ba0ab5f38b492355a187065682ad6d4bb148d56ae2168ba8ab530b6416d8350aaeb005caba4dc3840e370aa43c851290d569e1b7913eab4b17842ce4803885a0d341a580c9040e200aad1c1ff0089568680792aaab3f18ec2e980ab0b1d521ea4384d4ab3b03e467e8b7892b7256c6f7559b88ba3342accc32519a125b663a896cab2f2f940ec8b3cab2b08bc8da559386f22caaac8c2dd031201e2949c9cb1b5e4a4aac7c1151b7d56365b786d116e1562e431952eab130ec45ba55878702045aac2c52b0a4e107c04947f5812e02543fa4aa397122e345be8b8115462e2aac1c3b121f156060db81c1029155fe42e83b71c19456e00d801722b555f65dd8bcd1b462de226ac84d09a935be2118d6f0e2155ee1b88a56aaf32c44abbd53315f155d600c801b135d55beab78b9caae7165c523834f044a4b62ab8ca37169955be5f78bb129362f0aab6d49927de1e8c92f540980e65022ab2c6a72ac955ae5e694c119c22e02ab4cce11349559e0838042aacb33845c255638f5e2314907833f1f961bd42c050278f8e1ff48138c32aac3067c0ed555f903e3faaaaec79b1715556e16e82db052d55661b68b70aaaf177c1c580eb03c23c82aaac30b255e3ebc343868b0111276619b86f68c6f01ac4ec8636aaa706340c7834caaa32cb46708b42aa9f305c4298aae8b23365c3098590aa9b176492753c99f964f2444e44d5908e305c26a954b90a22abaaa4c3ab07ce0562aa3cce11d8555161928914aa8726dc6d149ed803627b22bccd1f1a6215e44bc5541803a03d2a9fc0c92369) (q (ReplayFast.packedGroup 6 0x28fab39c38d2ce55a5eaa981e4ad2b2ebca668bb6a2e32d7c8b88ba6ad271fb423c871ead230c7c4094d8f9b1e0062b47d00b2ce95a364e2859ead1714a4296871ea82b2f24a0a859ead130be417a8720ad0f1ad435c8836ad0b0bec17f87208d5f1abc3598836ad071af441b5681893e1b1a1f0c07507c159fe7d88b60acfb59bc0448c6b0e4159ee18287f6acf31f7c4084045808a011c3914f5f9ebe2fdab3bcee300f159d65de8ba916f62d845a28cbb17f159ce41e84ab053d59c61c38edcacdf1c8c58d871e8a47149c291871eacdb1c8429587229adf0e3c6384677911e1dd46b740c3acb619dc33a885501855996b328b42ab7717747744d779aee2e74add8beeacd70bd440855df979a2eec5fb8ba716f22d7caef8b42acd30b6c40c4679911e569233bd65b1046215433b8678accf17848b5877f106d599685d8b3eacc70e44798565b909a146a535ca6b296542be8578ba2ac9303541a05565951a2b5458a8c429d9b2a145668b0d18851a2e08683892c923eba343c31b04a20a7a306c6292aa20764ab2451b8a363b34423860d10aa030c34586872cb621449fe83830ece27bc41e85ad248d596e3ba8caf0b5a596aaaac7752bb13b3642a851b0c1a211cb3195551d9a5732b31c7752cc5555642a860d150657342e79554acc75764ae656619032203c17c831eab9f18a4ae7550397762d0ca818b7917ee2d7c5d3881f1975573eae78d96acbf2cf43d18b38ab5f12fc25e84fb0ab13fee1c7810094432e145d78b3716da0ec46ca451b8c1a211c44a851b0b963feca1f451b8a36211c42a80c30c1a597c2e785ad10a24f9c51083832b5d597e28d8a83108e22543068d372aaa2144510451b908e2254b29851a9d9b172c086838902023b34aaa5659acb23222510d65518062ef45f68c1116c22d145d48b7b2b72012c0ec80d5234a288447e836902595556aaa810d0712570c07b565d8b963ba2b2dccc12cb3022467e565780e20c82774c3871dd12bfe5c98bbd17da2dec1928afeacab56845fe8b570e9e2e7ab29c3871ddd47068e085baab8b081cae2565197ca30145d08b3d25122d62a35c6870d1651aab27c4190df5593617c829e9a77043469d564b8b961de441b564981120d82b23c043008a0d82b22c6d10e5e200ab21d41317d54fe611793f8ac83220c75d563fab2e49c2b1ec3ed021e33f265ec55f197958ee3b388832bcd58e611886fc87a30f3c1e8834d046203ac03c56378e0202ac37e460d9046215430651a38e6a468a750c0711b7e3a82b1ad19b182d58ce1e28a14ac630e1c798562f8a7a0c4c403550b88c2542a552c45d1549582e44e897f2c1558b62108498abaf09a45d4551183aa1a9a9d5d511118d452601f803b007a4522950cdcd16f143062f1877925413f761c48e958bc6430233cce951fba211c33c8c012bae4eaa33cc0c30cf2198caeb8c11070658845d4873510a2099ab10c5dd1459587e3b78cceabaf223c8a1c7672bcd3f7642380c30cf2183a74ac0c30cf22dea6dcccb11d291836306961e916f071467e460d9b723f7445b860d2285575636e86db0da2206c1db862910ba292452689bb19b222ec8e58d071bde526c8268ff10d4602bc8c0800e8c1b1b44061884d0c1a3b2c5bd8bf90ece44b44f78ccf04bd3f767ee95d2ab831eb45c84fdd916e57544268fdd179d544eaf394ed908e22527eec84d01862fb4331902d1fb9412e4e28e13996233b47098978a05b18a42af8ce1149229344dd8cd9122e22ec68391cb1bde413485e832d0656489c353889d03b2237c06c502b83b2412a45bc6772c4222dc33c8c14916f19dc5ff902d205619deb1088b70cee19e4601867920d71b648354677ac4222dc33c8677180535463ba94ec8cef588445b86791726211cb1088b70cf219dc33d8663177a35445e7519f9b2a2d126a8c55f064a305c1de893f122a25044a7949b23b62ea46a88c110f5a36545fc90b584d22d126a8c88f0ee615546a84b139b2a2ce245bd6211626211c8cf8bc517662f8c5c4881b0cc60cc4a078c01109a570445b90b51caa58b45248b9f137633648e5848b0b3d486e786885ca33f1b64aeb884d0db220744238bbd10a2486c604919f17c92c4e5898bc517662e245f195130abe5832b16c5e300a61de456f8695038606e477f49cf802e006c00c89ceac570e4477756298f7e2ed2924c77924912c4eb108b132c4b21347ee55db9112492aab5c3b1064a365451b8b28a47b220c9255217a496012281ec8890eea48f262ac7730bc63a72589c66310b255ac5898b81171a2dfc5c294df22be485c59682691c192c4eab588590cc60cc44268895179e012481e8b132bb631541c8876f108157d61348b96abb7576ca0a855f25f1576eb0694acaad755acae9c84d172555ae428956a96270c9442c83312ba6157ca608b131781574e1db8325122a58344a795f4aad70c9442c86630662576c90d956b2ada0124ae98391177a315479855db8cc6220caed87671d3a1d9c19288590662589462a94c117823d745894c55876e0c942af89152c1a35044a7845d1b2a3152b12c76710720d9c1928bab2c4e3d7455e8a75175e2bf41db8b3103b2492c63f9625169a18bc316911f206d589e2b484611a8158965d783b712ae34c445d896f0d56101429883071031576e19295db2ad9588e7da8cfeac43) (ReplayFast.packedGroup 6 0xc941a18b93040e21545ef914117da1774add8b6104262fe43b696a1182e187c8088582aefb35fc18780d1118d5dee22b845b1869544630d9510aef3360c5ee8beb0c2a2eea571c87115c55dde2568a829ea345bc7a85775a25e0c9c3dd86e112f156063b1883885271d8cade414b871203bc2ed92a7107a0a04149835d2b02052a090c121180a212c60857738192291abb7d14f01de218c00884430b3153de3b196a482435dcc36983890ace19942cd8a9115b22c644e28c112eea21f42ce8f6302423de4bb78ba30e522edc4db91f90c2a10b43d28803129a2ff4a7b83d30c02180c3b18b8d09961e9c5ad820b1ee95dd63c386e527cd5dce372878727ce166c658976f05d25dc643e8c10ab035604b4b576f8bde178c2ed8ba3176e10b430a93ccaedb370c2c044a18942112c23f858b22a15dae29184daa9af0ff41ff830929ad5da65de900b0b013bee77d8078897711bc21d84baaecf2eec5e68bdd0c2a339a648c72d1bc232446ae469597ba2f4c3d68bd88d231a444268694ac2f5d94b0b857eaecb15842af8bbeaec7212c9f351e78c2a19948f356179b0618545ee55ef8442093414e44f588de13d2adecedd04aa2c7a29dc30907ca14ea95dc37306524aeaa76d4ed0bc216744459376a9db304407780c916c2302caf7879b17f209a4ade838f01de146c3aa94ed107156f65de8bed17be185475c8c111752585c71184212b7a278ab0bcc110e9e3ae47ea8266abdf2fb45e78c11177a2d8460a874d06ee256c6aa9616a3cf28cc5188a3b1962249445d8df723ee1a8c21091e6a813148429686cca6df02cc0be8c3c9bf737ec2eb844714ed37ee6fd80f1070635ac1a7834d0df2065c2cc4dfbaec22d145d480f100ea174c2e08bed03b256541c18b61069a4dbc1ba804b00220f3c5ef8eb9182e2e4c30c86a713c627ac47b88b9025637ec788536f908e502405585d317da15cc6bd8839112a4dbc6108c0300e657ba9b7c59b0ece03c437d86fd088208a44ee8767199e01cc1c1834d0312031c08796a926de02649968f8eaec35acc54192d6abdf2ea422e86fb199e1bf4210844908822d84541822900f2277439e80f125ae2d140ec8375009612644c78999124a23f48fc812b17be03e4af752d781e20e3c2ed92d702955d76baf86fb01320be4bae880eaebf1bec79488192ebb12bc7d9575b8d322f3c75c8e62aeb3185486557578ac22f7abaac9bd196226544f0849d1de61ab2ba9c3872322030a82fc12720be1aaa57dcafb0b0146561e28315232a0ff2ba8c3311ca55d3e4268b82ae9b0dac1e2861f137d5d2e4469232ab572ef4ad58bf8ae1f36fc038970eae931ea43d588c893a3006c00b801913a15d1e10392b6ae8b0ec47f6961cae870edc5b157418ec637c2b9fcb390f362cfab9ec9410b495cee4b09068ae731d4c38f550f973e46945ab424f849e46621dfc7b52a1e0efa62fcc5f10515cde6048c0f0e66505aa3dc01b28f55cd60709594ae670fcc9cf9731802e591ab97c22f0e055cb631388c485af0b5c15e572788c65c9a636cc2704aa4edc9ce8c6ca76f09549db56d782125b5a8e4c03f00764724560539984aa4e62b95c0c91ffe482ab94c421297d5c9e33590a2ae4b00fc01d803315815c8e3a5874d16955b9e0ec8b2ea1eb10b49054a8b95163034b738bf295172a2c87a8b5cae431e6c5d0571fad8e3034b64cbf30e8a2e8ab63d6c92d8e2e9261bcbaf186e2f82b64c73f2d915c766678b5aae371bf41168078ae3308bca6d94d2ab0f0d74ac38364ae2f1e7cb1757158766231a8b0d7132aea01c416489d125b64582b89c7552cdd5c463ea880eae1f272c6609054ae1b1f1c6c2547b802e0064a3d570b807634fab55c7632d555c26b698b9f2e0f1d145f757058ea63a42254c4a910255c0e1c19306a82b551451842538eca094a75bcba31d6e5052a54d4a9176d5c06a2f86faadff47045cf874b17f945965d58bb7172a45945d956fd97c62ebc5cd949b17815bee1838404adf31cb414d82a1047a0d9c38696f799225852b7ac12b15d15bce9718826ade30b6440956ef863a0b7ab76c54b101d4b7612a92dc8633378461f8b3884970c643bb824b043e0a62b75c38500a61a1a838caf120e22bb2b74c05322755b9e3a38b5aadcb2fcc5f08b3916aa52f45154dbd970a36f459656e397ee418c5af53a187e24e82b70c4ef09d21a8ab6fcc090da62fdab6ec46f083d589e36d9626adb73ecc40956d9847a3572b6bc38106bd470639987391745123e229848f23815b5618e822b05415b4e396873917395b46399874b173d5b3e11386fcad9b2fac5c8908516f15b2e1f98088ad931d2c5ce56c78e822fd2b62cc0f0e7e2fdab61c0ef0281513e6988ced2932513c5fb56c18e8a1d1c5a556bf88de12da129c2530e495af6b4e8838ad77076459c56b9883a1c7a7bec8831ef95ade12a8320964f2d7c5fb8b91164e2de2b5ac36916515ace2ed9662acaf07940c681910b255936b2b8b1b2c995ac62ed838f183e02ac41e56af8bae33eab56ce570d5545ae2ed916aa9f353e45c44c998eda3262552c73715494b6e3ad92daad571fa491756a988fe59bab53c6fd0df608cc03b844aad4b09541c396a3963e3b72b50c88b106d4cfe99f8a46ad3f1bec9f352db8fb64b6ab4ec87d27cd5a6e5a68b9517624a245985699871e))) (q (q (ReplayFast.packedGroup 6 0x11ec12a87592cda4edc92880451db22b2cac7465b89fe0d44963858d0cb53fde36286cd0322078a7a8cd8d00da3fda745c0c901de15fc5de478f8c9e0aec9118864866b2c144268b24801733b46588561235215f4169817d09e22314456806b11ca2614505878f0016036419a97151ea225e2005c00b01663a2a3c7ccb10ac215f42788965085a108c3dd971501b202cc05889790f1e4c6ab8accb10afa13c462797751139143e00580b1263643fc28784ce954b5e3455256b1862a1cd429e804b03b21ab44f189e5125a264c7398e0f09361c248d154658bb64b5cb58919d249e13fc32e4e9f9f1e11ec83687551cb607fc13e96a69b8b0e0c0b34dc38aae01dc18f460fa7fa2134b894167a8665364088875b1d3e3df46e281671b8651945f6860f1d72305c7fd85cb00ae2ef45ef8b45172615840ec979b19c1183e0888f7d1b8a183aaa7c3b52e2951966e28f7d0222553a6e1c1111b8a059c3ad943329b2370ca328baf17762eac7fd8b3103b21a9c4f08ced19c23bf4b5cc85316fd51967be94d917da1d6c08894331d3e3df46e281671b86305c5e78ffb0b962d14ad581d90d4e278c4f089bb19da15f46708561172621545ef502b967240aca3255a3972221545ee4dc39b8a3df46e18c169fc71e2c3004dc39b865a642cd81111b8a059c7be943329b2553cb964dc39efa53645f694331efa371460b8dc31fc555ce96f8dbea4ab096c90ecb1f06b9370e0888f7d286627846768ce117f22e4c3d18853181534a60ff80c082cf5e847be94d917da0444a6c94331d3e3df49428a410b82059c75c8b611b022d145d4837503b2012c35389e311ee34ac2d5cdc30259059e74f92850eb65364088925502ce1f743ef85ab0042006c52885c1148e162469445ab94821704528979f0089059e52885c11482059c390871f2b4616ac23f834b012e0d3c42a921d0b1218420b3c5c100421c7c20c84792d721a4452895730b1221540b38610ad7329442e08d290b1255ca92ace9f0b8229043ad97a72d72148c92a57a7822237147be87d327f950ce08883831efa371430797a69a5334a4a198cfcaf4f0e0c6e28f7d29b25e965698c16af472f045e68619177d5e863ad96a4af3f096c7ca40c1948e030499f54e9a9d204b2bcec9b3235d5e6e5de8a49149a26ec45d857d0d5a56ac2988e28af332ebc61b857cae5b56ac5c993f31ac63382805d00b109a3b92997c61f2e2542c685884989b1311fc9978d88a9b31d6ca6c4ee59dca5d945d5571397a62f74b6dc7a317ad58f68d385812b172e9c2168bf6a75b154cb3041118222362e1148fde9b131f7440741118eb604446c4964f1f1d36266c4888f1b160442772d7651dc936263ad95e6916f2ccc7048bc082231d6c08895e682cb5a246c441118eb6011445b8111021e4eb2088c8b7012e220c44481110eb60114b1c80790df6111427b847f1fae58f40b28856916f1d6c0229359116e562ab08c099063d562e390966d0fbe005a9acd7390fba5c4a45bc11107061c74b0f875b2c7222dc0468301260922de23f8099265904463ad80451a124d64088966f002e2c6c23a9689102620444478fb282231d6c684961f2c720254088831f116e52ac83696daa6b31d6c02287210e461f7c9ac811119114eb60ad93aca9571a042e385b4a78f02b409648b782221c7445b93c69b171f4c3ad86fb29561f7c3ee8ccf2c7210ec21f801b150601e46b583832aa65844ac58d8b022a22dab08c10901d60502ac5c717087617920b2c10f02ca33f4063943301ca13fc03c505f8cfe1b1281ed23b094638da76bc7bf10c7212c60441b3831e06cc0f240ab8b824c3c018d72d111621f42e0877910621d8c018810d0dc638dc887852914ee58448a986931c863b5c146836280631d8cb9687790b8200c491d8d2f2b161962018d72d106200c4055865910c652ba055c5c12e5a21f43bc88310ec6443c0898115207a16cc4458ea901e202ac00894af00f102ae21e80ab1092591c349929b01323b2a81ec4191ae6011c04c929b10920fd2018c7790ec6443c3b78113207a44ac86e80750cae00c4754503d8b821de43b1910f2e5a222c43e903d0cc6417c42f8592a0bf03e40648c1117da2ea45a28b7b0a7a0dac0ec905ea21f1704887572d8b82518a887d10f18dd40f63ba88891d0d34be2ca939b0182007c63794f10b6d33765fc8cdd1a5e3052629c7af18a5337624495ab177a2fe44dd979519ba2fb4bcc8213041a08545b0903d177a2c945728a9d201615847e58bdf2ea6173c5a280d51d0618acb96579993762fe45de84892b565e5466e8bed2f32254c4f88c731b021cbc5b08c03207a207c805856117be2154ba98b930b9e2d14712964906ce0ef46e28c16a07b16042be80d50c522d1481e8c16af33206c369857d181618a4bcbc845182d337666e979597f230447b3937eaf27222cad24cddaf221224ad58bbd17f2254c4f88cdd0cee2d841b482131b0244cc6394cdd92a626ec5a28cdd233d5e461e283b1182e5e3e4248b9293bb184c2c9858f01c603b4224844113ba5b3c03c578d931e24948fc578b99164adabc4c5d32d415e1e1188078af0b2224bae900f10720b64147831eaf0700847cb5781908a302c40d8d1f0dee1e6c6088889106e1dd45b082131a6e2deabbfc76d07f156ee4a989bb06d62ef46ca80d5103e) (ReplayFast.packedGroup 6 0x46fe5dc861f17b51f7e3ef87dd002d46e636586c90aaa17a28d0d0d50b7545862de85b2a2b711cc56150d7979a5e8c5998b69169e41966cb91b92c6541565fb874316bd40ae5ec8bc916ea2cfc5f38c0f0cca076430c91d690bf2f845fb8b07205501c6421884521962f3c60a838f05d22224445885f10c230445f6924f069a2ef403894eca03f0e047d75013a0be337c33f8651022a46fa7d5c5d12071041e68485b30b6a041c0858d8f27213dce3ed90169e5b221c33f887a91a7177c02988d29d4312046b9801f2735397683291309c3b554c0f14dbf8ed258e4b304d5f8eba357a6b3c5552cc1326e0778c6b8baa414a591c20d0012483c19d817d1ee52c4e1f883f325ba005a55dc94d148529be029830b021a38740dc81e694474edc0228255184e31ac0e08360943b1d144124a0f8ee230824f6c567203d27a63a78c8b132a383c64d849893ab0e1c5ac49d195d22bb458e8f0115f1272e3ff8404936b171cb5049af87e6005a4d2c33107620cec4d2956b29d526965898bb092d7222c4049682859358a45db428d885a2cba04ecceb0afd022e59d8bfd17c625dc5cf4071a7f243045fc8ba9008f14f47a9402fa56e3f647f0401b9ff6173cb8a92af021a0a34bbb85b880335c845ce40178032006c00b80231576283a011c02f013a006c8ed80170032011c03882c9004501c68ed802f013a1f6c0454041adc215f201bc04b29f500be8ed80258032006c00b91d10032006c00b8025143a21344b5861f1d422752012c84316463a8417889e92f7628f445c8a31124a28cc426896b005e415400d8019002e010401280371b7e01c44d289af19be288c2b38ca113aa188c3128377076e272cac383e32e660ff41ff83c707020c2446289b5039a23424e5c01b002e00644d283b705e227a4017905506ee25846988ced109a25ac0208025006e272c94991cf13a23eac1048a2512f224d436d8f75055d275600d801700320bc44f497bb146633b4ab449af85e227a4bdd8a3319da213400d8019002e29bcab4402f8032006c00b804700e23974aba9117013a26bc4ea90d723b6006c00c8017239e0bc44f48829147a22e45198d3123422584198884d12d6098401b802f0ace3a844d29293076241a44bc833d01623cb2017d0d705e227a44d78829147a22e400c801b002e00bc50e89d523b6011c6df8a2319be359c4f689b503b242149c4901291d31ce44748e50a22f1d6439150d784c20bc4bdc89e89cbb27548ed884d12d6098417889e90036006400b8abb16465eecb878a3d117228cc6988041004a00dc1b691cf234236a41e288790c460cec91488c9196f08347e389789577210c8ed402fa3b6006400d8017109a25ac017861f23a100be8ed884d12d6158417889e913aa098400d8019002e00bc6df8ea1134a5c3c1b691cf07622afc6628829136a032451e838511724bdc0a049d587c6445a4e8c041004a365c8e783c50c4a188c72e833a939f275427988c50c6a0b4428b49af84c25c3a14dc2d50535269e30a8561196d234e2aa8777097d0b2603882c928f50bc68ed88d313da0bc4511801b0032005c426896b134e174c2f08a1d136a26bc8e7974d23a126be6df96591395269e46989ed110a006c00c8017135e518c4d349af85e2288c426896b0ace234c4f688850032005c00d89af004636fc0388abb013a1cdc7508c89134a272c1928cdb2aea435c4e7845d19a2274246bc153039a0f9c33880fd2e76235a05fc3250ace055407d80cb223e02fc4ab4cdb864a336a469c8d3139e1a644d780190036005c023802f22b656bc8ed884d12d6006400d801711a6273c2eb8a1d0c2a178c4da82f1144619942b38dbf00e245828adc01b0032005c46989cf0eda476c4d7915b23a145864dc8c891395234e8ed8019002e006c4d7802322c202741788a23109a25ac8fc89c913fe234c4e8c84b13a145868ed8abb8036006400b804722c10bc600c801b002e591c93585cf136a006400d8017157628746df80711912272c06a85c713da26bc01185cb139e14f40208025070e41540ec831500961d3c6bf88f911ee39cc4ca897113c6469424d8a2b25fe1aac84182d305e20f0c893526b803251a24d7cdbf00e232244e580190036005cb988abb144649ac44785d3249620dc69c90550ece02744d786d123b6006c00c8017109a213c8e7896b134a159c7ab526b802e006400d97311576288c6df80711912272c4f691db1096213496d91cf261627444b5809d139e1b642b3866524d52aee2e08abaae63006400d8017143a476c6df80711912272cb9889b506d6006c00c8017109a4b6c42791cf12d602744d2856100260ec45078d95129e245436c97b6ae630e2400d80192e615eee41483772f730db4b8757b7908a27422b4c5690dbe25e2bdac3891ec621c41af57b1af6220eabd9c38d02cd5ec641e8775112934462e28d10af5f065c32f57ad89f613fc36557ab8baa40c2bd4d5af0a4212fabd3cbbd0c52305abcfd58b20822f726e1c8111b86203aa3fcb650ae61a645978ba9109a21f45cc8ba728fe4504bcdcd631b2d59e6b449678af1b16c40e1966e952f5a2c54b966eaeeb034c2bf572d84b60302b8ac38f1c863ebc0db9696ab1f1eb45ee531b903e0dcc19e522386aa258469883e31b5e0ec41928207074a0cf41518acb81920814a3a4045984e)) (q (ReplayFast.packedGroup 6 0x4dacbaf975d063d4a560759294a6d7223432a936b2cc14a561c0834ca447039404751e59b225982835c49f27bd25ae3ad86fd0df622247b68ccb29b21f6412d96a70466106416e82d92e7221944b5881889571a0c2554ddf8e9e4692565c885106d258ebc3834a92a312ec23785590a423e3a485c7632bb117fe3b6967689571a1400b421f8ebe476c12a906b16f645ec1b38387043e0d9407c8c150e461c8422987df022a2f3c25580350ace3cca255cbcf17f2302c369832527fa0a8c2b390ca85475cf449f421f9bbe41ac8bd8387182a0e141b38bf916f6476c60586d304aa1d7c1f183570e461c84b3688b32cfa1ef476981bd17260c941d891e5054617fc6d7833d233e081c0648bbd28ea031c10282bf043e015c25584a5273517fe2298c0b164a2b9454e894f07420e9c1d287a305560a9c1548c17219625442b685fd0bfe242c2768f7485470ec419283e3122e24544b1894f074a36bc19e82a3040e2b2a8f2c367244545ee12a875f2d4541ae3af8ec586fe56f26efc2550ebe377c1bf8b1f26b5377e3af82550e4611ec2378ba90832476c5fc8b7b1bbe476caed93fc9bbf30543a28bcf18161b4c1b687a31056305c5198a311a6221245c983252a8a0ec48058567067a2f7c064917a92db174c64142398eea0dac3fd811904c215cc5928ae5153a576c9259311070e305c4478ba900ae20f45f68d7b078a07644b68bf91bbe300c22e872f04723b144b889e31e56101482296050f720b944688945252d3b1639791e49bbf476ca1d496da496223caed85730eea0e1c41e8d7b0b820dac37e8bed03b2305c1e293111752377c317862d12d9377e5f6885d149229344a988bb0d4e3b1475c496d97da076460b83c5164a2b9454e8ad31d8a255c69888bb12de4114795840505ca21545c98fef11a2498c4624239a496223c5f695db182e18bc3168ad303b20f142b98775070e20f46bd85c126222ea41b587fb047225b476289551a6227fc4b78405060e0a7c6c9823d180641ac6ef4ec5840e31dc762496d8eea1bf211cc1d9078a0e1c5928ae5153a2fe411c912105420a746018307047a1174202896d1ab908e60ec83c504c20cc4103911d12e23cac1f1929b04720b0c94a55cb819203b4ae5833c93bb5e5c37e82072c622d845c99721168a0da44ee8c2eae432e4c1de86fd040e58c45b0883718422ea4192833106de0cec4aa8c8b00924aee4479279182135a641e883b0ee6225206ec12b025a02bc06e47d9acda5c0439147d78fae1f6400b4c598dee316451c8573197220ac60a80c317be185430f8bed2f26305a1e0c3c1067e483c1a183290786455a038cbed0ae6030c5ef86150712300c5e78eb91ad22fe46268ba90bc643047b18e95107a2254038941e9ad318541c48119164a2b9454e95d708ba47e465e89c519b2278c6fa8c110ece20e4444800b182d01c65f68bbd01862f7c30a8c031ad22f3c75c807123f2313466c8bf913c61d9c6fa8c1080e3208c5d485e300e135a61c48faf255e35a400d4f6b987e28cc6988cb101aa0dcc39f87b12576482c936881f1ed54aee06a8373241e1bd495d83430302455ab87c1b7036a0d92b7ec5dd11295b262b38561179a3a1c5dd4517878a145a0cbc0ed032e164ab63c3150e8609c2b14c47d2d1644aa94fcb6110922e4c5a28eff108e3d9e18a81d90d322f7c75c86a713c227ac4b288b921fe28ac1cb92fe9dff2dec3fd86991dfe2ea424387612d32172c23a80552f521c7a77fcb7b1dfe3fec3aa8f669dff14f45a28e4913c626ec49689931dfe2fe475990ca9dff2dec01793c116c100be18a874f005d35560618a3faeb6220630a8bde8a3722048fc4487947e0e1c42385731dd6402c3bc851b23fa3ae4243451ba492146c51fd3111779146e445838d1dd621242b98a3f1d7259cc28d4a3f871a3bac5e7888b17da157c2b987792d8e030c6018bdf0c2a43045a281d92e321a9c5fc89e313764a7c2be44878ae628fc061877923fa43046aa41e78bc6014c3bc80f71dfe007c0f38097090e56ba6aacbdf17da18542b99628947f15ccac08a3f11162fb4b638d5529255b1e424967382ce5a643bc890126b6095493781c104560fd48e183052ce61c9294fc42d111221f460886d110fa2ea44dd85610afe10a4016929f15ca245c05988a306565e3a94fc9bb0ac215fc592842f005a3ba42f18b4501a64a7ab41c7ad17a54a464f189e1137633b4b1e9291235151fe5ef8c11168a450465889e1070e3924775947eac9b1ebcbaa564797463acc5f956338f362f4a4bed6050d46055c282897cac532f7c2b09492ab6f1a3c00b558796ea2cac5b68e4916c955d65f68e49182155ae2e993450b2640c4073c0e7011d55a666c89bb1dca5bf4b0b94c2aaa70e0c9238095038256da8d5c561234e15f46e080d3019a46aaa5ac85124b21e62188c6db06212a8e5518b8e85370c8404a964c843f087c14d94b4a9db11bc25bc439096d53ae23d947b8b6619f4a3442b380ee0acc1e783aca8d316dcbc685b2a68b4ac49a25463802e1a042da92f7836a1b1a96ec6fd0df608c42248078a5b703c43288592a527210c9f3409181222f4a049c09310491fde390966d0fed024639f8bd8811f023c0484093ad8e5b22048c0930122005a935c61f1b513dae0c08f6aa3b709543af9110a3a32ef48e7c61f17bd) (ReplayFast.packedGroup 6 0x2caa7d3c36b06ea2d1a787cb7916be32ec5fb4e45a5963fa40f14d478902147404b8ff699d75de45b58b672b0e2de4ba18cad9c8a46a2528cb431b422eea503cc0f16862fac7248ba6910322045f249a7a85e11f46f44881995a2ed2266c88117790c862bf8cbf126107ceb2e8845015607ccb29887d177907ce03880ab0ede26d4aec89a701860c84b0f8a51080e3e9c675881f2f1e1584bae97b717b229f45628b0517a2035429e873503b20dac6a386270c5607cc47c895513ca30ec71286ab01f2081c3318fd30dfd07ce3df87350ac21b644ff8a071e1e1e84620845b118a0f747e581f30999351e0ec853d1c92351c4f189e511ee3c3c246812c99d71dbcaec80ab134e030cb0f925128fe5d7c9768ceb16695d7e5b5861524a551fe928876f136a5764b0f8b3716da4bb606a8fb50b0149463b789b52bb2587c4e0895924a22cdc5b6836b1f4a2db471288492a6d494665889e1138223f44de8e730ede576405589b500e2269c061961f1f4e29449288bd914fa2b145828b3517322dac3df8c3b03b214f439a8e4923461aac3cf8f0f0c56144c0d68312a4a301c44d3876f2bb2587c65889e1136a1854ac38ceb8156030c976965294a32cec5ea8bfd17662f8cbdc8b9f14a218546754d1781925652190d65310fa269c6018321108a0e1c775965310fa58c4928823d015601c44d380c30ede57644da859b1af62f7c5a28ba91822302c30a87352aea345c62052518ede26d4b29887d17d90c863b795d900e20e1c7758057053e0c8417b907524a2023a675cceb1c914bb630a807110fa51fa7d3c0712b2e2f9459e8bd716e618548a08cb113c2302c356887d2c963dea656cb3d17ae45045b94a5196762f545f18fa716e1269e61382550ede11f473295d908ea015c0388387053522265c18b7f165a45045b1478f89924bb2147c459092901c6038888914a2166c421828f1af634da147c849111229447e4884300e25e044d387730eb61dd4394828f15fe17046978421221e044c422878f17f23a9c656973380922d22656ccad04262dea656cb7b195a2e4a528c84914a14cfe4218b9294a301c45288843177929464218a50a44b0c9449f4a51851e269c3ba875b2f024cfcbaf88891ef25e0442389a70eb61dd4394828f070634dc52885d3108621149128eb91d4e08f46018bcf148b11745228d9ea67f269c3b9884317514aa65f797bb173d316609b836280e3210c03849f5a85e5cca038c9a70ee62ea44238bdf0ae63164bde842d10925e044d3875b0eea1ca4147888900e24aa41c18d372556570c2e38207267e07fc644912d022a0fd44228ea719721bdc30a89f51d562cdc5a982ad0a623f82954c07118b25ef42b99781134e1d6c3ba8729051e0e0c95588451d4e200c1ea8a3525524892bdfc5e105d101c64d3875b1112316471788492b4a01c2bdec28f17f15eee5b88b5719762cea62cc5732f02269c3b9875b0eea1ca41478b7b17f22d8460196752b56084c1b486d118b15e06423978110861af2bdccbd50ac22ecabdbcb990ac22e52bd4cbd30ac22ec2bc8cb510ac22d32bc7cb310ac22cd2bc0c8891ef2269c3b9875b2f1e170469b8d2f221e044c3c78889051e269c3b9978f0b8234dc7bc875b1a5e20ec88780f908420d9c42187750e522ea45fc8b61168a5e045f681d9009623d4095578f908e210cbc2cbcf0ace2f7abbbc9411b3d5d7e5bd8bf917262d8466d8c02aeaf2f0c5c08b69169e336c5e24f57973a2d945be8b4b19b62e7a57fcbb116fe2d345d98cdb16cd269e444924b111220e41c18889106e269c2e0828f108a212442190cb16f62fe45e78c0b1726043c5b085670da63d5a4d3c88910720e2444488390706222441b9757134e21249258afeaebb2dac2b08b66aeaf269c444883906ce2124421828f2eae2dec5e7810f168a2ef4ad59791227d5d5e44495e6934f222441c83831112483441c83671092210c147924b21962dec5fc8bed021e2d145b089a7177954068a08b32a7c3025c04a87f8934f084c4d34aff851e171c4218afea7372d241928b4692d72d243a48b7c818f031c047410f97260c945bd4043821e010a35ed757177912be1c6834c851f1d9c44488370d7a12bc3b386fd111220e4147943a8d7b12bc3b386fd05b21bec44485d3273620e414782332cc200849f044af8ece222440c8811095e025418283030df620dcbaf8ccb0ba617849f0801f2a0112be44487671e52204440c88450df6210c9cd88370ff212bcbaf85d30d7a25aab35c3032cd550eebaf943b0df942662e5876108ea4264296946890db172c7fe8475112a21b49c785b88f0b1e146408bf8aeb74f3c86e4fe9a59601d40c88fe8ab0b023c00b92ef08765612771c7691dc55cf6676896510ba180c1d7814d07595cee5ac87a316a93dde7bb91ccae631b744bc81f50e210a361468b30a44b44b49128c889d973b2c1fa86c7012e03ca9a7c3e507ce0ecc9a757219bea286c6ef56a39bea576e4f08fe392ca3f8a7a0cf412b5f21345bd4e638cca398a88bc5c7159538a641e88390b8e225234dc4212d3d03ae075869a8a43172c3b68e2908ea41b429095ae84cf3ae41334df18ede37c24b5c8890ece20e441b86fb0dfa212443283d92f0a112c4b5841904fa445aa1dd75d27bf0b6418f490784860c24483539b915e22243b388372c72)))) (q (q (q (ReplayFast.packedGroup 6 0x33b44ff951710ba30246208c0e938f49bc955835f07e64d4a23bc22f04a249bc4fa835e81cb403471680970132039423893732b0a3b1c117825e81cb026404b823d201a38b442680e501f2044c937808f040e08bc425847704be210c42793252d263e3cb9c87292e6a03241a683af2fd22f6c5dc8b5d168230345d28c132352271c64657e9904a28cc51c8ced19165fa4bf5d7eb2fdb303c5af8c8d174d5fae2f697ef2a2a09c499b97eaafd32cc459a91a916855cd6b9a8825146628e46768c8b2fd217b4a8a97ef04e25fb418a8b3eafdf2d4430f8b4cafdb09c499d97eb862a2e8abf4cb4316be4cec5d357e78bda0edc5c1861f16fd5cd65c78c13076e5cd2072d00d0132025c716835f26424d4c1f79247045e0d2c716808f2b2a0394421944907be112c991573597b62ee46098dcf9b9e46a2806d01f021a4abc1f983f107de4c8404493b30b724d4c806825f2e6a023a806c22910860d2ca24900c8b7311c42e685b8afcb289439d8e5e8533088c14b82990ee2015abf1c53103921b1abf0cc29104e1cec5ad56038c2a580abefc5610c3a10ac73544e98ac218742748e6aafbb2f745f5866517995f6e00d902aafb3199429e8df50d561864ad057d790a62772bd3c76f18415dc64298b82ad7f006c59f5605ab762922ae1ca4f019222e49ed81c9080956865f581d9168555ae524892d1c1d4366328956aa15308a41025029af4e2fb27b1c6291b413c3644a8338853759b414d4ee994e64a6c047496794ea259c683416182c2023a75bd223069931262af8c49105127764ee8b7a9cd31d345b04dad8abe39a44144d0b88765afa638c5c51a15307e332899f983e3042174c747205100c60bc81810d4d006e0188bb700362e8c63885e117ce173c5e482e901862f6430a8bfd08ba47dc4e28665189a2fcc08c8c111b5a58acad08b5b176e2f9c5e48bd90c2a11748fb89c5196237dc21584230cca33644f189c913fe32f458c8ad915221a8cb02853312ca158487f86012e6202c44518aeb133e235438987cb099d36b643e8eb698e33044638887d0b3931c66d682e90062030c5ec801b17462ff463889c51dd22f2422e91f718222b2c5f34ee99b5a42a2638ccb105d200c40618bd9176e303c30f856102322c6456c8a9118e134fe40e845d0ac227144fd949b1942169466687110ce202e41778d3e9b5b30446d688850b3936b6018801b174636b45e482e917fa030c5ec811917ce3ba48fc4dad98220e24513872905d200c40618bd9176e303c30f856100362e8c5fe80f72c622fccb2386d1085a26ec65c8a49040e46a46cb83af1bc62dd207bc10d07122a0cae1971501ed31c6005857e983f21345ec40318bb636b40188c1f16e900c66d68f790712176c00d82e918e22f24086830b1856436453b8529090200c457191531506390a018cdad0bb631c45e48a771ef243641858389107a006c8a988951c8600c45414c7198223de41c4801b17460ba45fe884d10fa31c45ec8f0d181d36b62ed8389107a3de400d8ba305d22ff4bda8bc92ee21be40378bd91b5a303cbea8b75182231c4786cf6317ce365c78691f8afab03bca3e57719ef25dc400d82e90bb60e2441e877f2f6a2f247bc8ba317fa303c608884d18e23d8c5ec8be7029647e4a448b74af6b043488750d98d6e0c2a81ec5db10793ba675b89c48037178c774801a9ec721344428bd90c322f9a090c6030c0205cc2058c3c80373d8c00d826917e61e8c4298c04803730444268bd9071209a45f9903d16ea31c45f3812117920434bda801aa07b2d6c5c68c1104d22fcc1c4884d17b23d8c1748bfd06d2336c10985670ac230bc5e48bb70c2640f40804f63981e5dc47b14dadaee23de26b1c5db1b590ba660882e91083210c60746e98eaa3d72174c8590dd20ba42f0884b06724f9a174cbe7109a2f6430c86e927222f241c48f79176e0ba42f1928117e6591c09089bb21b22dd2174c6e91ef22edc1c4884d17b21864174833910822dd43b08d971ac6591a374c84f0dd13ade5db8bd9181e2f9c30c8b1915b22a44658800b2c2d1ba64268bd910fa303c4428be70c324e445e48665171a1ba42f185db176e33845248a4d1376336445d8eb71bed1ba63748dad17e51ba64268bd910fa303c4428be70c322e34bea8d971492254c4dd832506624e445e48567146e2d6cbe08bb71bee1ba4afc57d5a7222f245ba838f215604845f94d4b9a960cea436c7611ffa353c565887d10d94e461c485cf061630acbea8a7327215f562e78c2b08fa0c2c0e2868aafa759f4b36968b06b64d4abe8c71b22594e469c885b11db15f3e0e2967caf9b399c9f357cb8ec24262890c20722415f0e05597c2aeff5dfc608469f818620f4423884d1076567c34f57c981de458abe3c5d71ad15f163ba8c82af87225474357c18bb60e448c85099a132353abded4f701855eee2ee8c84902f1c841418816af734a7c5f657b78eaa58e2bc0c38723215d7e12a8724aebb11ec38f574387225602b5acba11bbe2d62b2ec79d17ad561e3b38e9c9bd7360c6f5547f968a58d46b18da0a5db2dfc5968b7d169232ec5c352a9a5522eca928c7e927cd473e5a18bbb1e1e2e9a7f4cbd9167e2dd40098b8c964f2c9c6074c51a03a188462888f49b3703546cd8d969fa7305c5de8b45239e394c52489bb1b422dea7d3cfa72d6a) (ReplayFast.packedGroup 6 0x332c5c68b7d1cae2dfc0618b830ac25d3c6f1834d27f2081c0648b4906422cb46b78b9286430c8493c57f78706332c5c68b7d1cae5d3c524892d172622146b78df1165a4aac5a4979b840e49e2ae9ce5716fe030c5c1856116c64cfc5c88d97149226ec6d08b2d2fee5692665ce5701862e0c5bf974f00e21d9c5c8861f2ba62e144478ccb2bee579c5c08b2d16c65e6c6d155d3ae9e1d9cae98b7d1cae2dfc34c80c3170601c45c8861f2e9e1d9c5c48b631ca637ac52480d519b22cb48fc838902022e02005c6151c46278c4f089bb19da25940054e638c2a398abfbc88517250c8e15a82df040a0bd41914e57ae9e395c2e98c8327532e4c421884b27515fce15a820499071d9c6414e57ae9e5fdc72b87672ba7579ca32c8831725395eae98b8d170a5fcc99f8b911cae2a0c5be8b4917122e0c30c8b932ff22e04a328ef516595fde72b97f315062d245b183692fee2e3418a97fb172621345c18f4b170a33546478a4f117236f4b658404aff72e34bf98b7d170a395c5a48b8917022e4cbfcc45d109a2e0c55291f7165a33647bc89e310fa37d430c8b90afef5fcc5be8b85171201c45c897f70bb617045968b8103b25fc488457f7ae9e1d9cb5857f58226443abf9cf912e9d395eba7963126225acc2e985c116fa2e0472b8b92afe318647054e57970a5d3cb298b89109a48f443e8b83171a5f6472b91f8ae9f2e1c5c988432e9d382e3328e0b23f130f63988d1f0f6e47a461e57eb88ba159c4c889c50b4a328407e94fa987b34c43dc91ed223e30f2bf4c3872f615576422955cafcf0e1c3bf4f039e062e32bc8c5e30b962cb45c081d919cd5d3e5c887a32e97212c5c556f98cca3132b65c1c91c8545b64238b82808f5b2c5c296f917060e445c6974b172621f4860916d20ae3bbc5be8b8116fe011c5c3574bad962e14b7c8b8317221864ba58a492e695d2eb7c8b832d962e145c88b8919b238343b795eb2bb25d165be91f917015cd6729961f2afd5b2eb65979317215b2e33b85e12d955be61c8884d0186176c4238b912f6219dcb65d6311c1953fe3b691fc891739cc4ff88070916390264cc88b0c9e56942e9883b106e32642c79053089221940c994ff29cb03cc04b851f29c959ce1068579225d56fe3bb8eb4a5931da44074db38dca36ca884d74f172539b62b08e6c9e0738345c88e77908a56fa306d2af204a094486a44e78b961d846b5400b94da158430a857f10ba05f42be84f115ea0b4c46283dd11fe2ad430186010162102c0ab8e77033a1e743538b8d13c6278468684e7171e20a41bc800a89cf158430a857d0842139c5be842d22122e1a273c6990ac201c45c88489170a18643fd8a6d15ea18344db8cb1137625344f08a491d1a1804351885d09ce1414169902e8c1b01c43b9860d133939f62198f030a8126765c38b910ac22e1430c92528c1b01c45c88561170a18642be91a70ae629b457a8f4f085226743d18e010f72231447f83dd1cee25944f0860d18aa2e4a73bc5610c06180428781570106133a4cecb7f0c3e15843fd8a49148629344dd8cd9129a22ec8d3857d084210b42178b7d2ce6180c30080b102e639dc5c296030d46055c2828541133a241273bd2c91cfa39dc5c056738ee659cc5c285dd2d633a745c956738cca2e4c5c088831d61585e31980d31989583e658800b234d29be1c285cd14dd15e640d881f0af1502e07686fb08921104a058078ab0b10ecb6e54d7a46e0d92a05d6cf01c54f1e021937382b6031a9b7c5d50b2640c40715275870a56f285cc0f30a3a42e28cac8432ec53da63688a449e474f1c2bf4ec78ac2012c5248a4d137623dc49688bb234e15f49eb80c9019a108c1a78aeb24e935365f5853d181d34ae3aa8f6917c532366fc960e824300a40904c5186ea535a58dc3252e8903de9c880f694e71b44b7c4a2781a63142510d3112ce5271e2b9961681eb595407a451780524dba049c823012512f61b4919482db54dc510416986d6145a074c64f2e95023e074808e82b7056c047416382c6023a089c113011d037e06f808e81c7038c04740e181c2023a00fc01f02d1007600e816c88ef00740b44117803a045a07acb5716762e7c6468bfc81cb4034716884d047a039433f868f0d1a4ecc0448477260e502c1af8a7300aa081c2d685b1011e210c434884f109634dc695843b097a12e420f87691a99039611e900d109a039423b89c7040e5b2c1af8115002e2c6c983884f10f6210c42580f5144e221c4418d2baef234ac7639551149254547914ec7a6a63b1c5ab9337173d4d4e5af9337174d3b1e7638b4d2f222d6470d86d91c2628ca763c73b06f64cdc67983b716f934ae5ff8b5d171e2d045d28c1317d233840ec83750e7a012c6958a48944f403442588431d8e212c421900d26a62adc806884326a6289c4259372944f21348df8a271b054dceb2a9373181a2d6c5d18a2700962f9c2f68a4903b2504e1ba8d2aa6e74dcca298a2728254dceb2a85ed1492293449688bb1c922d2c8b4c37522d14d4e4268c1318022d0c6078b5f174e289cbbc8beb1deb0dd4b584ec7acaa21344128a39191628cc67697e92fd65f9c5a140f581ca5b2c1af811514e6212c4218017260e4034716808f047a21346c6846d1dea10ec2e2841f2ef2137437d80751dc61ca407a834d075e514c4128a331472)) (q (ReplayFast.packedGroup 6 0x4f9a8b6d73b22b20d9c9f387a306ee0da4a00944502ce3a545418ba122da2ed48b1c0ef0bb63de496b888f22c545b63d18bfb27ce15cc06197130c3e45b48bcc88327f945b671797bf178e5be45f25159a2b25cec1ba965ea2b32d7c1ba8b4288ef12ac43d41bb8eba5bb2062c0c5037611da062c0c50376007a8a7c5bd08fa16ca691c31d1a4536ee35186a709da36ea813c7c50ffa4eac813509b89fe11327b6c42d0e8a206c6308213042a08347e588bd118a13cc2768585093a03540264cef904a33bc1e64f4b8b9230aa4cec3c523510a4e3769178808f37bc2be8c4f22b1002e14d8f4b28f2011c0058889052645b2444c88b1ed90a4e5c2909b05262dfc023800b213a2cb42b085ef1e962e1c75b829b171a26745368af5156a0d9c1c1838716c6393c4448b4901aa27043a18959078232e284dcb8505262dfc2b085ef008e002c84e8b2d0ec220f441c85cb10fa3ae47a5804700161d841498b7f133a04640ec89b90d4e2d8c4f1838309ce4cfc4dd96a52ee615fa7a5d09b229e426c0058269165a011c3b08ffd1702211c7a58b82a137002c0238b93213622147b6509b808e002c3b08b93109a2e0c5c88269165a0a4c5bf8b85213635ac5b1911d81aa37aa84dc04700161d845c9884d17062e441498b7f133a172cbc88dbd1701421e4f08e089b670e1c511400b97262df414d8b8d133a011c005888510962e2c4218b912b4a2cb46d98b870eaa594c5a485ed13d2292a005c84d17062df414d8b8d05262dfc4ce8047170a210c5c8800b0f5a19945c38b810eaa4e445968e4913c2279467689e92e6a2d2275bcb931d6e2e1c369974a9d6f2e4c14d80471d6e421c5c0886d8b9621b2843ceb704d22cb45c980470eaa21345c1829316fe26747a5888510fa2e145c881d90cca36e469e4f4b85262dfc4ce80472bce3db45b18b850cca457a75bcb93008e2df475b8b81210e1ba4023875517262df475b8b81210e579c5b1884d170620741498b7f165a5d347a55087910a21f48434eb79726011c3aa884d05362e34149899d2722445c5968b851c92278c4f289bb13d222246678b4892a309a43aa97b70706333c2ff89ef00aa01d41eb89511d6d421e5c2829b171a0a4c5bf8b91112a21345c18665001536f66dc89e09a2f1784b50429b85362cb468b80470eb6426a14dcd17008e321414d4d179a2e178c59685dd0535345e0238b7d1a2e17842e78b811b7a2e1ca3286e89b7b2e140388b9105262dfc21691cb137629240388b91133a011c6e28e529a2f01c45c8829316fe26740238b2d00ae36f4a6c85c716c62e04a068da3138225648438d1725d9421e0238dbd29b22d8c4ce8b2d05262dfc2e38b811b4627044ac807117223d4684381689b7b2cb414dcb8500e22e441498b7f133a011c6e295d116c50a4e4ce804714da2bd455a93a916c65fcc596836b05362d247a88071172233548848b8503b25d445248a4d149e23dc45d88b91b7a3cac18482930bae1ab43538b7d0a725df43444293808e3d4414987552d6144262e98c849ea3011c1498e6705362d245c6804705261d547a88b852f125fcc59693a916c62e444ce8d972aba292a7a8cb8d2fe60a6c5a4804705261d54596899d2ff22df44b5ce4913d2279214dc04705261d54bf9896b00e24c4412a93b7070e015c14d496b808e5fcc59693a916c626745c8896b170a0764ba88a4d11765e042e086a717021994884496b808e174cbc0429392d60e1c4b58293008d25ae9d48e4f2fe62d245b18b87165a0dac0238a6d15ea2ad4a13823d1ea224ccbfd96c71722570452497fd1ede2df44b5911caffb51945c64f519ea22e1aa13d4271ea3293cae080711ea157069d48b63133a5d445c85427808e5fec5c895c1171a1d6ca1357fb92665fcc596804700e22e3493c8b7d229e3dbabfcc7551841509e8889426afe7011c2ed83891ef24a148558b87171a57048a7c87d1725436637e92dd046208a486c4e4b87062904be085db1ef203bcbea914f1506051c16e92d71c96042403c81e5111651229d4c0470706059c9d4574f87060d7464481c124414cfe1c1825b267d574eada92b110ae0894bf9533f86ba3224890c1c1022d26764ce933e9cef40241b2499d808e26745bf91210ba632145c6888b067239da99fc99d16fe44845c880470ba632145c687ad170e1d5499f555d93d22df2890cb93170a21345c186191e953ed60ff82329ea355745c64e578eaa3ed24f4c3750096322c4f48f0724f102b62c080ad025126764ce8d6e9a2f44840b4499d8c3e4422023d74f1cae2dfc0618b83008e1db44ce861f0c2a2e448fe8b84933b5d3c023876d1cae030c5c18b7f0dca345cae98b8517263d444f189bb11122674bfbc87d2bcd3d4672b80c31706574c5c28b932e9e011c3b69791106e21f45c88f51137629246b58e529ea3395c0618b832ba62e1468b8b2d03b22dfc353866517021ab4298974f008e1db42b088890afa10847a855d3ae9e011c2ee876d267f2b2c5c94d17808e09a4ba74ccb911e4832190d3d52fd5011e72b80c317062dfc023861f1add011e6658b8d16fa395c0618b8316fe5d3c5c48321170a398c5c08d17008e03de2e780f69a2f2dfc5c18561165a392477a89e3169226ec4448d170afd0c8672b80c317062dfcae997f706420ebc8d48d6fa67e2e42190d5d30706) (ReplayFast.packedGroup 6 0x2164b9d904b1aee15ac01e8243048220fcb2f804b1d5e2c3484893fd109a5c4c2b397eb12f20c949305091a10a21640ec97f10c1d3abe02583c5210a11745878ea7132e29fc42c87a304262c5461e892b132227ec13c849b199a0c1c29887bd22f2205241fcb0f10b2166c53f883f1d5e45e47bc4eaf961e12246bb973b1d4e216477e80c31dca4cbc757456b961e12246bb8331210a1174753871113f6347c2b5928b2122597c7bc883f1dfa10b4a015091961e12246bb885920965cec842845d1d4e1c44501893321220cc48388a01055a34644fd8ced09ae29fc3fd804b228e4f64a8282770a122fc418493a91e3600da945ca7f10b245e22b5cb0f091235dc42c904b2e76421422e8ea70e22280c4999091066241c4500894113f634c467683c5132e135c52290d3103e15ac19d833d206a05fc6cb5261909e002a8f5c0e3028d00c63328619146628c451d8ced124a22ec42e82d30061476634695b6806325942b385a300621a9ca9a89790c06067c05c88c507324e9273cc663210a2164426867f2e2639e497d50d5a56248ca78cc6251e314216587935ca047159c6164fc38bb634e273dc561085a47aa587c85907f64ff226bc7b70f522fc21fdcb0f10b229fca2783f107e6005c73d940107f64bec28183ef07c62134b898567210a48045198a312e76412c676892509ae5264338885b0b46067c8c94e7b8eb6220c8118d6c961f513c930848914fe2c3c73d875b110635b440788110a525a1cb4492011b8539ee93083fb25f62164a008b0f0cc62134b898567289e29fc42792012e76412c3a8882b146628c467689250b3e114c83c84ab293e1864a4c4b0f90b22134b89944f14fe21ec42788871106527ca00861925be42121fdd44f24c229fc42c83fb27fa21347969713293e18645879401109e52649008a492e76412c73d4b0f91064ebc43d44d7947a22e45198ced293221e442d84f32b810fee1fd847d10b2135ca32802289af21641f893fc87f7513c1fd93a70b762164393907927664ff21fdd44f161e527c1fd85bb20f219f4340802287f729fca27952d2e76498442c8b0f293e412c64394011c0628ec68c8a39191628cc6768de91e96597c3a8804b01f20454089812b0e4e41e411e90d5004609dca3791d907f63bf426b91a92e252c3e53f944f10b22c3c9459400961f216453f944f2a5a412cb9d92610ea2209c9fe8a3b1a323f0c2dd9079161d54b63af975e9f8703e40868fc32cbd4b7ea968a32a2b71f748ad5261a67a4b7c93055c187fa0c249d5546587e64ff296fc453267a4b7c97d88590952412ca32949f2b8250044148a31124a47dc30755c1a93e29fc6e28b1b96365112a58d30b27f952262b386192912167a58dcb1b001651e642c884f27f9519653f855510b21d74a27880f110e4ff2a27c85914fe1f6c9fe52ed8ace183a930ca7f0eba498438f52df94fe1d7423a8de725be0454a3252df90b211d44cd965f074616ec2db8efd0cc617142e5949f280218a470a44a994fe12a4930c7db155d12a69008a7e84a7095496f875d1dba338c0e080170fbe0bdc34384a904a5421642c882510521ca41b395bd2095415eb6997069e53204479487f896372164a3c904b2e760ef4192869914fe5704b898619191e352c5248a4300560b44109820912a625345f88acd161a1ea4842926125da3bf482b8b1b099618045838bf90b9e3a72976d261210a29fc2ed8e9d2961498634c947910b25704b89973b064a0ef482586191a96084c6478a4912a6421497683312cbe4984a5852ed90b2412c192833114fe20fc5fc89a511064bb474392faa10b51e4b9d8325077a0e5442c904b2b825c4c30c8d4b04262fc43d48b0d159a323c52489530662513c4f0896f005629fc3ad883f2cbe07648428d450a7642543448c7eab8351e41988699109a0122a58d47906621a64024547990b24ff442c884d2e260ef419294792b824beaa3cd47929620dacb2f55c190b22134b898c8f149229fc2b389171d4e55763ed9200a96329fc3ba94792cbe004c77e85c1261d51e6aaa8a7ea5db527c30c9445064a0e542b38ea72bf1498653f8883293e216442697130c3251141de832520961d6c3ed880f10221c7c39082f50a3a498497d89bf1dfa4c2c6e152618fb63dcc6e151599106012282bca7f29625ea265eccb1235520fe5578389197a29fc4418d51107d3f8e30f960e997b2fbc7538bf10f521eac5868acd10b217842e785db0bc6527c9f792fb1dfa030c99e94790abe1174b89915925da32f44e289c9016632c44b289ff23961804090878b03ea1c5241fca7f11063f8c394883f1aed3f8e82b8efd10b2030cb89861f2f522fbc7538bf12aba17842e785e3160e456497d933d138a3f8c930555d94fe220c41d505794fe21648bc9056a96321340618dc510aa5ef4024800aa8f35144583416382c652c442b54658fbe5d74089542788f611f408a8d8f022550361c2810d19c54eae9d48bf10f7255929d4c7ab0f463b32976cee521c624fc216894122b32c1cab7504ba2b20d9c9f3904b17ee2d7c1bb836928022de40b38e9518022a0c5d39163018645e48b6cbbb1c5e5efc5e697dd2ef23132825d15906ce4f9cb9d916d06ee0da4a00944502ce3a547538bef15062e748b180c317625c4cbd4861f25da38bcbdf8bc3160e412c6cf52eda2f2))) (q (q (ReplayFast.packedGroup 6 0x550a307cb4710724aac8968cfd0ece34a228cc383070e2d1c5af939b16a22d34ba68b288a2f212c2e385d30bba1784442884d172e2efc5d58b330a2e079428c8bc90ece20e41b3884f0016004caf38b688a33171c42592f10a2f171c7a14511910a599c72244d787120974a6b907886431d8c6ab4285809627ec19040b990b229fc05c933d004650041428fdd2cbd0a1605c933d14fe21640119401050a52c477e429590b2008ca008a7f01724cf42eb8d12850b21649fe885900465004587857301865c4c30f8e9310b2008ca008a7f110602e499e87732bce5112011c0b9210a2c3c753899709ae29fc3fd885927fa2134b898b1b00465cec82592e31a8e28cc51c8ced12ca322c4ff8df90a320a1477e861f0ac246a46708e6b198a25e416988c500d623fc50689850352102c28b843303de02dc3d190030a221f32142c28510b22c3c0118d471462249458d93fd109a5c4c05c933d210a135c53f8295293e155444385d10c1e184c362905f09564bec1708ca10c164eaa307c85927fa2c3c011860f1a8d182e2b3867101fa168a142cb1b0a322c3c753908500464b8c42c8d47147227fc6fc8a3327fa2134b8980b9267a265c53f87fb2cbe3f8c77e85d90509146626b807b00fa01fc9d5428590b22c3c0118d47147a22e45198ced20964ff405c933d14fe0a14a4f8555110e1464a2283c51b2e184c36286cf095607243f1936d0809146628c8613249d146642c8b0f00464b8c825860b19e50a1642c8b0f0046351c5198ced27fa2134b8986190a31008e42c93fd109a5c4c142949f0c3202e499e8a7f1b52511414a965f197a008c65e885927fa2134b898285293e18646d49445052a597c1c580b9267a014c53f87772dd60fbc4fa94990a96292425f8cd908a611c48fb92fa80470e2c02987772dd657bcb6b802306be152c082846b097d32f6142949f052a32f4b2f429590b24ff442697130c3238543348294997b21649fe884d2e260a14a4f86191b5202e499e8b0f1d4e17642e68efd25f632f4816884f28510a5642c93fd109a5c4c30c8b1b0172265c26b8a7f0ff60de40ec8e151052199c51d8a3d275622ec45c807d0d5a498c817428594fe02e499e877710b24ff442697130aaa221c75a8d230956435477e861f050a177cb2f860f1c350a1642c93fd14fe02e499e8777110e155475a84ab101e1f8400b8d231a4a1b340ee81df036e06d403c8ec709820a1414a8362963721649fe884d2e260f24312885d1492343458d88289cf30e2cbe44b1ba10a39e43968a7f01724cf442c8b0f27fa21341e497130c4a21745248d0d1a8e1ddc52688bb06ce0de4b2f96eb1636527c0eb86a70cc62c1c967810d0b7227d273cc85927fa21341e497130c4a33c26bbc62f19e5351e82596f2963702e499e8a7f06ce0db4a228b1780a657bc2aa85df1e4e130420c80e1020a051a25bc46d096d2abe33e912488a31a0458b40b9955e11442448b0f10b20794a009057210a3a9c26b8a7f109a5c4c58d949f110e351c97d882508ba28e45189189132a27fc4929533199a325c2fb8e511b3e39e43de80b90ce221ec9d5970b07c60f240e983792325351e58d949f10b2122458781e52802415c6a3811906f220b45198ced0cfe29fc4438859109a5c4c42794990c26187c77e85bd19be164c3648115231d351e58d949f2c26597a58dc859109a5c4c2448b0f03ca500482b8619104a183e5198ced0a33213ca4c445189122c3c42c81e52802415c8428ea709ae14642288825146628e451d8ced13fe346445d93fd109a5c4c2b08efd0b7a170ca4f965f0c3235144fc866706f2076442e86630cd20f2424793ab0bef1c44177870a8a33216497692fa88a321642288efd0ac2183a228cb1b10b6184c40f8489161e21640f2940120ae135c53f8451104e28cc518896128f250a49fe884d2e2618942f886190bee17e4a4f83a70cfe221c1f183e507ce16cc3628f2d2756114c29887bd0a31334e0e9817f1af92c6e2448b0f10b20794a00905719a65c4c2b08efd08a233cc1db9479285115ae1c0914c88a321640f2940109122c3c1bc836d2cbe51141858b1b233907962b592fb09122c3c6bb81e508a20c2c58dd10d185511466bb856b25f612240f28b0f14fe216458d949f111e3b1c2288d470cfe4ff2763c0750aa613fc8984d47a25610646a34b1b9aee45e458d4d7790b2334cb89856b25f612248428b0f132e29fc2e085cf0b8e3bf4b2f949f1b0615840ec911d288a0e0c94886a72a6a199c9fe96412e76412c6bb884f1d8e55b20f2c56b25f6122453f92732aaa0c2c1c4810d150605240a381b9031a0794447883aa4e745e4a22885919a65c4c2b592fb09122c3cb2f8d2f24e63bf28bcc85914fe45e469b51478b820e241c18d2ea123170441e8d6b071234ba757c049107f2154005456ba10a11742448b0f1d4e29fc42c856b288a0e0c41f949f19a65c4c2b391f70c325fc44e281d91c26597c77e91630297052c5414cd390b2514265ec6650c1d20fe2b594450706421422e859b09122c3c75384d714fe216444797bf249634dcb2f973b209635dc2e9804b1dfa030c77292ab2e26081c513883f0cde19c49d5824319a520fe30f8b0f1d4e42148a48997189a526c5228bf1161a271412087ab197915ae2b58a7f2516492a2b5d08509122c3c7538a7f0ff6) (ReplayFast.packedGroup 6 0x290c4a781e5093239542779094815302a40c186d90407210c6044183815222140b2813506721462054c88502ca04d441d833919062134054884f1d6d02a640e836707060edc05486d90db61b7456a8b15151a2f5c6028bc7167a2dcc05f88ab113a24f43d987b51eea231415781d301a218941d0818283cb1f1cafe413583ca152409a829502ca2214427884b108621cc56585fb0dfe1f8c3f087751012202c00b86c50d9a077c1ed970f04be080c0ff82df256202e4aef46ff8bf61bfa3fac84b01711bfe442816510762b2cbf38549910a212c421920d27cd14461829172826b0a540b288850cfe20ec28886ff012e15246389409026a3fda37fc511222e1d844428165052a1bfc3fa80170fd64a4a288c88502ca0a5488b86ff0cfe14443f787ed1902516c00b4511910a059414a91170dfe19fc7ac852b0a221fd642587f48dff19fc3f187e11012005c36681b50b690a560b288851a6e0a52307c84d10862f342b38bdc8a2f43ec5d942958c1e17ec442884f0a2e0594426884b10862b2c41d95a5070e1bfc1f8887b0cc619fca2e838725ce5c4c2b38ea710064aa414a8c00900724fcbbb8f568dff12ac23b83f3002e3fdc2a685490efd183e42185171096213c00583251cdd17ee421884b02ca32149f345179096210c1fdc0b917ed07964428d3702cb210c1fd81e510960594a6c93e687f707940b28885250505960f2884b02ca17742f085d30b8e22141f883f3002e1fb4421832107f64a041aa8e6487f7402c1fd91ce854f1d543ed91991f1e09f4a2f86fe83cb171c30785e11666174c5d5884d177e17745cb8517001605941f1900b110a212c5e382a72bce210c5e681e50ece4c22153cac114f22c045b4953901aa0ec46ca894f12ae0e844a68cbf20d20e942bf85810bea17ec15382ab1605183e421860e8d6b0c941d8836b137d183e0b283f107e6005c25588851096145c1f185c70ba6402c2ee85e1109a1a6435a860f0a9a1f8440787290ece20d475380b917762e9c5a18bf71e1e200c70e94492f5e1b2a307c00b20162134b2a8f090c1e30045d38b431812303ca418b5f08ba5664501831516f224ccae292b68c1f28346588ced1a0e545c99a8d2917b22cfc56c8b190c1e3012694d0fb2cb92836b2a896f13222714abc83b7132e283459d8b5706ea3ec2506ca0d2bce0e0c3bf8e2d248e03e42d2845d2b61265eb2a8bfd17b22cfc56c8ba3180a0a145ad46b5aca648f49f3451787de059226bcbb3176a2e5439a916482cb213c28b884b0b8e174c80585dd0bc22214426800b02ca135c35a89971d6a28345b88b3b06de4214b298b56941b34a45068ab116e650745348af116ce2cac77e8b64941b0c94ad88e9308ba33445069653017134a65b58b99064a3a4c6944eb596363a4c6a3845d1e4e3ad45b583251a513c9e5da959916cd3ad675a8ab116e650745348af116563bf630789fa9d6b56640098b3c9d271fecb2a87410e6a594c5f74d4796e22f545d98013167534a65ea959b17ad344e5a38b51169a004c59449978d6a135c0b2800b1096174c2f0884d132e0e1c65ec79d14192c6e5cc8b65172a004c5974b0f9d2211da4cbc88510720d749838996941b2f5c5da8b3d16e62d641b780128d6b1ad426b81650a2e212c2e985dd0bc222144268a0d0f3a271465889c917f62f5c5d08bb5167a5d0430f8b591bee10b45f8875513d1283628b85c70ba6402c2f08885225a579c1c18cfd01f249bc2d1828103fe198c060887b250246ea4cbc71908ed1ad628b870509ae21640b287fb1096171c2e9900b0bc22214426912d2bce0e0c67e823d0e5203e4937828103fe554c12f9221060652ec43d834d0cc60ebc2d18f09138a272467689ff188246a45eb44d782ca1fec00585171096171c2e9900b0bba135c35a8843290630245d389fb1402289422e8941064a56742d246b589ae14664218c0089af059428b85c70ba6402c2ee85e1110a210c5d384d710f6146441c871906b914665a18bbb001621341b38835070e0e0c28c8f0f16f20c9406a83b113d2255419e44d78b8e1774255887309ae4c120b2c00b1096174c2f08885109a059435a8bfd10822c3c5db92810eaa0d9caf38fe88d6b212c949884b180a1b6428b85dd17462c645488ad90bc22cfc4268bd90ba62edc2e3900b110a1ad430788408d6b2e8c38289c513f6367c331887b2ca61ef4b2a8ccc8c1f187c50641658016212c2f085d3110a2134038816518122f5c5da8b3d01721d9c41c83670026579c5b941658c1e059444285d30bc2145c005884d17aa1ad45b880711802212c8a190848d6b01c4192899682cb22143ed847710f61d6c35a8164932f30045d9974d1675183e038800b0a2e171c2e9900b0bba178442686990e0a1b64307899706ce0e0c58d83252a8a0ec44a7898f067a351c65e873d1a262e9a65ec7052af232f46948ba69a8f2cd406a8bac9a5332f4689cb952e9a2cba65ec6d9121a27fc9ea893f1282325c826897908ba367c14282a30ce202bcb854b1b956229a45788b6b16f22d9c5958b650c3e1cf41428a0d9962289419587ab2355265e38286d90b8e174c2f085dd1096183c13080712016265c3b38a0d225a33f469492aa941b02e48e74997910a20e2307c0710016145c2f085c70ba6402c442884d0a3248f40388b5f169a2ca4bf7860f2a8a)) (q (ReplayFast.packedGroup 6 0x27ac45c8b3d01963bb46d287ff1e4e3af45158ccf16b13c9e248884f0d5d3c3e96084909dfb2a4c55986190f7e2f52776cd970f3a2aca75bc79d0923032cb5f8c11109a02a45ec8be71086303c30c849116ea3adc6cb8a49137631145db8ce9109e09aa75bc843109a02a4bed4491982221345ec80a917ce30144218c0f0c325afc0ec8491179219942b395db0d4d12460658d6b07065afc60880a917ce07644218c0f109a2f6430c8ce90b962edc5d18561109e17b45248a4d137622ec2be857f1a521ab4248849301920d3caca820728262d6a75acbb70c2a5622749c32506d63654698896f0ffe1ecc3da89cb226a0734ab24e45871240f270ecd1f19625db437b42c985922eca694c6152c8d046e08d8ba2927f1e6cb2840cb927e210c0654d27ac662f5a663c7bf05922f5c7318bc6836303f40d84aab97de2fc43df8bf2927f304460586af027b1d549b840cb827a032a2a4c38f0bb64b5cbe440cb998e3204065811b27ce1dbc357884d01522a4c9608a830f7e2d645eb8ab31dea2cf42a48b73127e2ed47319715178d15265ac83151b2e0f141b48a4b149e39cc45c840503ae07442a4493f8bb60e3cbb097c88d5f56e4601411b973e1efc5d040cb9902301455596bf198e2e8c3b78b5b00963204608884f001602a45f3884d17b218645fe801b0e5207641ba8e0b179209ac06586af248e03e4095811b11e91abe7168229265217040648d37025a21a438088f90b6610844ca8d26819730440548be7109a2f6430c96bf17462ff40ec8e0b17920dd4025800b180a1f2c00d8b1915222b646d28fe929661abc792893f18fe29240f485c11a5e032c33489932ef658b2135c26b07062dd2357cc1101522f9c4268bd90c325afc5d18bfd03b2382c5e4837500363fa43578f24998f1db49f34c819802303c3df8c08964f2134a3b4695964e1a544f18cc68d2b2c9c5ec85cb17322d443a78c810a7a173c59a804b13261274210892d10b21a54bcd8700964f173c5a28c110b96171c5938c81175234a44f195749a532d842e08bbd137624b48a091a716f603241c1979b069d34060648b02998f320459385cf0b962d145ec8e4917313216aba8ba89903171c5f64b2790b217042e38b272632497c2e385c110a2360a593c5c10b8e2c9c6c1965b28663aba593cd8329ee596a581c3af1bb12b2e2fc83aa951b1b94567872d23b6300a506c3cb05a244ca4cfd1c11386367a4cbc7651b2518e6244809284d75afc0058325182202a45f38a13176e07641e2833110b22c64548801b06ce2f648158c8f0c324d1c1c38a49149a293c617918b07ca2d6c91c85c1132622ec45c8207041e03240688a2b0c721654135826d174610846a2849918fe14e4893493f864a0f148c5899f0c322f9c0548c108d5f170442c893f0b8216d42db85290d5e111c887875506725f3c43488952956527400b46af8b8216d42c78a77132e1abc32e80771895265e2e087550eda34ba49fc93f0b2a29dc94694ba927f110408948ab967a2f945d08b7323aa3922442c34f046234041a6484181b60024afd440f88aa103c891811d093120d6337867111a91a7e1c18d6b0d3e1dfa405d6851eb6204a404c23d1f4a09d2401c65907aa196411883510f0b1964118858d0e011bfe66383428d6f19947c091cc8c1f173c19c88690b6917ee5ec96bf22822dd2277c79d0ff651dc3fd8bb509de2d6425e8369078a2f5c8d48a4f117249c40d0873719e6301c5258e73149226ec1988a7f015222045f281d704d21526b5a87c50f8e1ecc3da956489df187cb2e8bd88567089c1ed82b2818b031444580a9287d03160628f590d0219f400b85c71d0e20ec1c3877f052e193c928907885ef4a3495694a4852f05942e3923b22a2463c36793cf217103162e3883b06ce3a1c0628165052e0e1c228877f231e11f438d92cb002e16c41b283e307d60bdcbad923a85ef184c3278b272bba1e1214bc5c721bd03162e38d370b8e4b6c0b28057018a3d642db867d0d021adc00b83831ad60a5c3bf825d260a1444393429784a232d417b82970456088403c843d022503162e380c51ad50ace1918856818b222c2e392db02ca015c054883109de1adc2ca95b50b1e31bc95880c508a215243bf914f08f61c6c00b82b3011e0facae94549a95e556c128824d28dd0ace958888b015211ec38d808f0566574a277c16521ba193427d84ef0cfa1a042d8965889df171c96d8c6f2bc6459a16fd65d0c3e3bb214acd3b0c1905962e38451204a19f434541358c4a2322054c8852b4a212c054867f026a0594565876d110a320c2288f591c8a14747fb40a9910a059409a833901522fec4428165026a0ce46418bfd0f3a1462054c13502ca2b2c3b78c8301522d6c0c1cb590f3a3cfa054c13502ca320c0548bc717921e747a140a9815204d40b28acb0eda320c0c1829517461e744218ba6852b49840548183026a0594565876f0eda1ca444283391906213434c82950c1e0b7c69b8f4885bf060c22e8699109a22140b2813519060ce456587290eda1dbc14a959902ca04d46418840852b117414a879d1a6e2dd214ac325052a1e745ec42958ace33445128b19132d060e09a816515961db439488851076320c4268ad5162a2a345eb8c0517422cf42b3845d00960e0c4278b7300160c9446b88431812243448a89ed132a) (ReplayFast.packedGroup 6 0x35ac1348b7b168a0f14b028d96827b04f4bdd8c1117f217743b096a126fd04f62ee8761027a1efe6b58b7a827b17743b096a1182e09a45a28f8d1f221bf42108bbd040e05a44ab8cbf2f9633fc5e7411b981630449b8811b177a04f464c937685930e34798413d8236302c6089383177a302c60880cb108e04f460186d911561efc1648b608f7f302c60186d9108e304406587370f7e2f3cbc28eb912ee38e45d4497798161224608879b2bae2fe23dfc9770f7e30424bbc2610bb62a0cbda86e31c8629dc8a948ab981604f460186d9108e2fb45de8c1101962d141648b611156099c5d448ab977a22ac60842c9890e02ac5d48bcf2f0a3ae492d413d977a302c608813d0591200607e80fb18690b2660580cb0592121cbe08057070e12461908d9305f25ada164cbed18222d847228b4504ce2ea4733937084cf1d3c8d28a51143d046e605811b04ce52149f893750592121c5b0857317da133435e8c11100209a45a28f67092120065f685730b9635ac1348b7b168a524c6d08663138223f461d80f90b690b264008c030ae62fb46088ba926ea28fc0f982c8900315cc5f684cd0d7a302c60880cb0f362fe44008ba9136a07cc4bb8b6112d62d124dacbed0ae613345ef8bcf1bea278c4dd8e57279925de5d4890b16c2377c50c89bb1cae15f2400cc11181615cc5f684cd0f362fe4243880104d22fb426686bd00aa524c2908eb89003121c19896992f71099e605811b04ce3d52248c8490015099e39485730eaa1dbc3b68c030186099c164cbed099a2ea45b08c1101ee3bd45a2411b8ae6302c60880cb28ee589460b8bdf0d7a222c08d872926ea21243aa876f0eda300c5b08ba90db20c54bc98b4505922d845a2804b06ea0c540058b7b021e0ec406a89ed292a2f3c4aa89570b8e39cc65f8d19100e15fc09685310c26072436742c9870634dc95585c7040e2f3c95b8c651c7d046e5ef93751092002c8fe89b5179e2ea44458c111072345c1b3811b168a2c9454e8ae52bce594c5bd8b61076226fc05f95a7062a1d3ca4a86210c3a108c4aa90352f15046e1c1810e819712440c180a918161e7416481830152046c06587bd2c4a305cbc28d1711165e2444495e7064259d47c787d90df6096c20c96a683070b240c18bcf1e86060c1648eb7178d060e4bb88010306046c0658ad3962659c24bbd47712ed20064bb88590306046c0658ad3109a22547b788012bce21542f195cc95a725dc42c81830592046c0658cbd2f0a3ae456988951ede2004af385e3292532f64bb88590306046c3de8cbd07e20fcc97793e6997b046c0c187bd019642744bb8859109e1c7c3908e91011a11bc12d804319fa5f344bb800b197a12424bbc1830592046c24880cb2c4a25dc4218c0910864274ad08cc71f224f92663cbeb213a2d0cbee8bbb2ef25d9c8af89e313d62de44dd88b91bde03246ec83af142a2d7c555cb1326b525deb1281830592046c2488bed182e3ae4243909d168a25dc5de84cd22be4a7a4bbc183092222ae60587bf9f224dc2347cb9712ee2cca0c1c68f1086032c164818320161a3c42684912c865de43df88ab176a2f5c6048bc70f5a37d46de8bf091575de43ce8bcd17ba5f74b5141838d1e124442181830f7f2e843ce8ba683071a3c42184912c86032c34788431c8a12440c188ab1679060e24887bd02360c840c184910a7a046c06587bd00960dd43df4a5186ea012c3a781d90a7a346415688bb025a3f8472480c91b911efe3a7871f0f7e1c82347c0cb17522fb43478a5116c239145a2804b06ea12445d48b610e9e0b2429e8c0b0236032c3de879b17f23e3c3ec87bf88a608f43df4a5182361ef4190468f97522fb41648bcf092214f408d87bd177a1a3c4238bdf1d7213346fa8f5313c62fe466c90a51f1d1a3e164811b287e3c3444a86e90bc90b2608d849101961ef41648ce90d1e41b485581010b8e2944423884303e62f7c5de8ba917da2d145b0861512d5294608d82c90d1e42ac2e380cb02021ef4836928119d2124444a884d2ef2213c5558bdd17d62d0c5dd8a07174e15844f1896b13762d7c52893c119d52aae08d80cb0f7a0b2434792812156171c44a884f19d22134bbc810120da12442f68a4d152722ec3ce8ba117ca392459e468f81960b2441c84efad3a4dd2164c2c90236032c3de838309de3a7c39044ef89de4f9a164c0cb0592046c3de871f0e422a4c637868f20112a4e08d80cb0f7a0d6439048ab8f3a2d0a164c4ef09224e0c1644801867250fa277c4ef06ce046c24880cb0f7a26d44218b4517da4dd40f9906d1f1e2d843908ba908a608f43a7804b0a7a1efe24d839b8736383a277d39102350b2608d93910922302c054811b01960e0c101884d0f7a2acc6a788aa82371244357811b1086320208dcf0f09221abc42680cb01522a4c79382c91c8a13bc8608aab023513be79384910f7e032c35780a915260b24722884d09de36947fd88011ad52aae66387ad0b9e598c5554801998e178c5d042c989221efc59e86af109a02a477e8eed152639245d0959717ae032c75e82c91b4a3a4ca088a4f0d5a1a9c45c88010cca28ac5e389d51dd62d62749c5d71ad50b2624887bf167a3af400586af109a02a477e8eed152639245d087c70f8a41947498b5926220b22776c4910d5e02a4549884d0f7e278467687ad1556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fb45928a9d15ca17040ea85b7225603e408a866303b20dd42ae88f511f223dc698899513c60acc0388c170f0a3ee43538c030c265e94317923b1d52108406491dd28821d9c6b58b7b078a0d0c96690348f0b01c49ac875b1fae4ff2159cbed12be30420eacb6117522d14025829717da114c0ea84210566300c887873d01f2126434fc99911fa157233cce5516f515760ec837502550ace0ea842108a617045b08b45052e2fb423e82b300e237143ad8b7b284e07642da8663182e2fb4be7836504ba51acbd291d685672ea40258c1102361d3c4288499108a2654bd289e5190907560ea82b31822046c4228c170f5a3f545fc42b38b821654064923b0c262d845d48b4500960a5c5f680711b8a305c7d38b7b03b204b499c8d9683ab17042ca80c92476184c5b08ba9168a012c14b8bed212234bc0ea8bf90efe01c460b81d906ea04b447a8ced0f4633846058853053507562e0914717522d84601873d212248ec3098a770b2a114c025829717da2c9454e8ae50ece1e149918c110d3e305c03c853d17be138c24d8701132a08a44f29553248e388c35687b50b6219a433381d5118e519c1708c32852f0594608888f052e174c69b82b2897b154c51f42b391562ea45b0816518220a5c4478b7b056612f4ad28b44897b30448848c03179e11744b6876717f21b441098071182e1cf434c8b25153a2b94025836f078a12f421095b517be19e419d8327187a27ec2ae467988ba255469889ff0abb17dcbf544bd8e7a348483142b396c22dec0b28c11052e25b43b38bf9042601c460b91091806174c44788ab10760d9c1598d2f0842418c4fb895914ae0a6c191c85301710ace0b2867918210a5e0b28c11111e0a5c69c82b301861af40b28c11052e223c4558c832b4a59d2159c16518220a5c4478d36852f2ef40b28c1100e2305c44788ab17521a645b085c70bc22f3c8058b45052e300c061873d17be187c1598b7b2bce0e0c3b392ab17f256ac10386d119710ace6088071182e187c22e873d00962c945728da3136e32c4ba68c752fd620742fb4297915617845a285c7177a05946088071182e1d6c6e28b7b2d1e0acc4e089591ea105964558ba916c21fec08d897717f2211460b829702ca171c2e985e1105e402c5de8b4518ca27a44de86fb084215f430f93d085672f3cb118b7a82cb1fec08d8853064633dc15980210ff6046c4bb8bf9115605943aa8fd50dfa157481f844b145207fc3cc8d910fb259b43f4946282cb33dc08787fb023621140058323177a305c5bd83c516c20da415981e9164a2a745728c0301862f7c35e861f23523f4c25e918b185e29240b283e507ce033c06b820f137633645e78ca120290c8e3fd811b12ee2fe44228c17052e33dc5bd83c516c20da415983150646081c0ff8853021e277498988311cfd0c8e3fd811b10a60acc14b897717f21fec08d86fd108a33dc1ed810f001620c460b8b7b078a2d841b488ab17521d3c19193452562164c07695cb168a2554698804b191625bc7078f7f1f3533de15982970ff6046c4bb8bf9108a22ac5d48b610e9e08a437e883126520d2c06483af032633dc0779345168a0ad40258375215208f47078931191634644b9967f07c641dc67e4cf78042430c429944885670a5c3fd811b12ee2fe41598d4f10a233da6a7cdfb21b24d144188231110a345e3808441011d33de5ef87fb023625dc5fc884505662d8414b8315182e22ac5d4874f177a1af430f8d6b0eaa20c467b8b4500960dd4429800b21f64aac6e88a4899ef300c3fd811b108a305c4558ba902ca2f3c22e924701f216944e28cb119da3a2c675cb0310b90ace3fd811b12ee2fe4422829716c20c545bd8369056633ac4298c1716f60f140878cf70dfa58dc4188bdf1a2e365cae1918a9a2f184c30f8bbd0882038c2c94cf78df257da675c7fb115625dc5fc811b108a305c14b8b7b078a2d841b4831517521d3c37d87011062081c429800b021e3094989892b07c6549413842b38ff6046c4bb8bf9108a305c14b8b7b16c20da44558ba9168a0acc3808207257624ac6128cbd90a6002a159cb450ff6046c42982b295df2ef442a80d51b9e2f7a159c7fb0236211460b8b7b16c20da400582b3177a035457793d0856710845b088ab1752012c14b87fb023625dc5fc874f088227743aa959f1062300cbfa9247179e5e1407c845d2162169214bc7fb023625dc5fc8845182e22ac5d48b610e9e2c9454e8ae5197a174c19c8c03052e2f3c22e95a51a6e20dc7d38b4516f6567c1e2804b17be214c005810f017e0acc2108499132233b469883111ca636c4a6442b38e02163c1038613185d0a5e4bb8bf9197a1fec08d88ab1d0e567c2e9883b067221148a38d3710a6114422097f5052e0acc9584cbd8ff6046c4bb8bf9108a305c5de95a5168a32f42e3833901862f7c35e861f1a6e366c5bd4cbd915656943fd811b12ee2fe44228bcf17522ef45a28b6118ca1d54af389e916f61bec4de842119fd31965a28b6120162f3c5d48bbd182e300c061845d17be187c6cd8b7b070638b49559247040e03e493c8cf70b4925de3fd8c64915725dc4478c11115632665fc888b26fd319608d884526fd28fe3269130943f50fc4dac845023525de8fd877302362114bbf8c1691571db48fd813d0bba222c60b8f9101862ef45ef861f0eda) (q (ReplayFast.packedGroup 6 0x305c3da879d0f662fb43a58825147622ec5928a9d15ca2f7cbd28e2b204e19a433387d08f1330544128a331a6233b460b836d078a27743c4820718ee3b0a3c4cc15104a28cc6768c17078a58dc4ee448ba87210265f68c1508122ea460888971092226c6648b93164a2a745728bf9108a211c6058bdf1a021e24adc848b177a34845a282671d122d82245c6d90e9618542b090f118fa327c7159189147219a4195832d09160c34bbd478997be2fe429e8331164a2a74572931f06ee380c3cf87a1146628e451889651ce6322c4ca9137005e1e243c58b451a422ef426686bd18fa2454303842306563dd2690c803253934064238bdf084231f45de880308924da263ec6151cd9102644d88491726225c60a8c1117da2a745728489108e33245fc8845181631f45de84cd0d7a10246018d01084239ac9e08e689a03300c7c68bf888131ccc60e86d92b7239ac5188915193e0cac19684092c1531f622388030b2e31f443245138cd2580a286c4650a1a144c3004cf78dae33ae1958914913721245c98c1516f653544148a331a6236bc1038845181621245bd941f182a53545c98c1126e20984372884717be4efc60583b1153a2b9460186af0e664b549698a33147215bc2b68d3113fe1e84a0b91b1113533263728cbd908a4dd2641c8ad11922414451840b03512776bd2948a8d434c14350835e82f305e40be812c8cf319e45c9497785ba064c03c40fd81fa1db4450493197ae23be30f8bb49157153c22284c09143579cb7e8d6a8bff37dc21086a32bca428a07ec84901f914e63b68cc881fb03f400594ff009103f63b686fd0eda3bdc3b69639045217fc1eb80fc852f40849b940fda4463762036c06d0236211429c80fd0eda01b408d86fd040e0a5c7c88b61182e40a44508b7b04d22d141b78c2f19792286036811b10a20a5c07e85391f222ef43b686fb0876111437e823100f208a49118c172052108435e857d13762924675406d81fa14e43b688a116f622ac2eb8447145e37ec03684c11d5a1544bc348ab852e03f429c88a116f604440388bed2052030c1348383168a36340ec8eb9056634f2450c071182e14e407e8297078a3e448148d97149256ec85a4539852e14e450f807113b920263c28c168a7303f429c8761052e371445595e68a732fe460186d101fa0a5c5f683830a721e1460b97c71ad22ef480580c3099a178c7098eb9210e2d1229cc38301fa0a5c2e587851ad10b0e27e84b88537030c266410390a2046a07ec0fd16f623bc5a2829717da2ea40818bcf16c207643c28c1705360b0c60197f117be030c6fd885102361d9c96e42c382221d5460885391bf64b7214dc785182e03f45bd8bf905363714a1b429b852e040c3c28c1711de2d145f681d917522f3c60197f128822f7a07ecb61175223bc5a2804b052e2fb4081836f01fa2ef480580d503b23c8c2668847205103f64bb811b00e2305c05c829b12ee046c0388c1718162d844778b4506de2ea4025829717da040c5e78b25153a2b944958931191633b468c88bb12e607641e2855d1e3641149c48a2b0f521eac07e82e518850a6e4bb811b0ece01c460b8c0b16c223bc5a2836f06622ea4025829717da040c5e78b25153a2b9414d8a4f140626644048c031faa1f647ef8421088208f40ff820720ce08cc13782c305b23b549ac8f1b03360c2495c480982361d9c605804b179e1cf422e8e3f093612643de85310842204c75683072e8d0a6e4bb811b00e2305c5b088ef168a0dbc1988ba900960a5c5f68103179e2c9457288fd12b222e40ec83c505364e2451582e51012300c39e80491fce2282404c36f03b24e241e28a2b05ca012c7ea8809084209b48338c7711410a6e4c78c75132225644bb811b0ece01c460b8b6111de2d141b7833102060a5c6418fd50fb23f7c22081ff040e28a41198c7705b20a6c76a935910aa3ccc1f68eb92f0a5e94b9e4c83917223f408d8071182e302c1988b61175223bc5a2804b052e2fb40818bcf164a2b94601873d1c7e4f5402487c9114125de198829712ed20263aa88090fb1319618f8077296930f693c8a5194a224c2450c3c50aba3cac07e88a0947f31945de48ef91de2ef408c810317520a5c5f68a3f182230f4632cd55180530f614b811911de28fc08d83892f2e304442c889525020fe251fc10317520a5c5f68071182e40a44fb875b1b8a2dec1e28a3f1492217251fcb7b02062ea414b89bb2bd233724fbc071182e1fec5de8bcf164a2a745728c0301862f7c8fc8fe3138923be54182971c8a152447780710ece277660b80b912ef214ca0f48ef852e3de4455d28702351a2e077888482072a0c08185cf11562ef471b8e43061606e4294868a9157040c14b857301ed1e1603889b483ab002c1de918a820707545de829717da2ea45a2859b16c22c9454e8ae50f0a01c460b902911562fe46c095ab0566040a455c29700e240a45b0837517da07645de8ba900961d9c15988f50aba04b407c80d516f637141c189ef248d1e165a28ba91822046c422853997da305c8148ef518061eb45fc875512d5040e1ba81d9009623d4495896f1322278480e855d025a4f5c24c8fe10d4e02bc08185130a7223ac47788c7119647c417683c6856701c460b8bbd196233b46228ce116f60a6c42a8bdf235234048d341d596c22ea45a2804b052e) (ReplayFast.packedGroup 6 0x1bc192812f1096301c2b8836b18962d043ed83a48ae333b41de885d109a01bc09791bf109602e46038613016a34c41928c77067a081c0648fdf22a215c2625c84d06d20dac5ae8b4124020e96b098570825f04bc67683bd10ba13cc05a88870ff61bac4b08d31064a0db46d78979193a0cf478a8a0d245207c4464922b0f0e289436f879101720e941d583e30162228c56887db0ea62c3a61ac6e10f56312a097cced077a217427980b50d32213403786eb12c234c4192812f237e0db46d78c9d067a3c54168857720b6232455e8d3c825f33b41de885d0c2602d44438573186a19fc2de8cdf0d9206d40979150986b02d434c884d00de30d467683bd10ba13cc37589611a620c941b68daf193a3c54168905b1192159c5608d3c986b2f6c2b38bca984b1b445e145718ae22f6a53dcadd152a30d24d3c67f1e5a226e1f883f3134e4d541ad93948ae32f2c5ff8567144902d6559884d00de1bac6988ced077a2164192885d09e6184cbbc8a7b15ce226c53e8bd11e3630943ce97490f562f64471891d118a0db463b833d040e3f7c5ea8a25019215cc82c80b50842111c2c980db1732046461f85eb1472166c4ca8571001a477410c4c25909a32dc44dc84d00de33b41de885d15ce2acc53d88592ef20db41de8ced191e2a04564885d0c4a15cc27986eb12c234c41928c77067a081c16888cd119224f44718d3d12f211b40f88c250dfa108422387291736209c51c899518962104157804b11363dd2625c9611f7e1e446254d3d8bf23f1c0f694a69137104c44d4d218f3a32de4258bd698973dd41d54ab38dca1fd24b6cd31077a0c941b68daf245232da037c06f15661fd2236c2d126ce295a037c46d00de2acc67683bd10b22fe403689dd0f5a30443ba896c88db01bc67683bd08da2f7c550d1a9177911b60378ced10b202a4625406f95662134037943d109a087c036406f909a11b469883bd064a030c690858f00de2a82690cab317f250dc2ed8b45047201b2559c8591a422acc426806d1a7a030c2ed8b4510a208e49bb4d3d95662134036876f109a5a940364ab39a4233b41de885915662f7c4ee91a90ba62ef2559cced077a02a469e8ab310b934f60548d2119da353c3b38883247a50ea52ccd3114b13486676963100da21340548d210ece34f46a7cbe721662f6269ecced077a58c4036885d01522134559c79d10962aca690cd31107a0d9c81d4c7d81020562625d7791ca92a8641e859306ce3c12375cced0dd62c745928335015242cc5844a599f3a31da375cd31077a0c9462580c900be016c03e807f00ba01ec63e8ecd068208345508a5912c233b442e87a300461bac4bc8851160a17e47e38939055d312e1b68c4a9a031eb458c4c4b877a33b46908b05191e2c24698805f00b601f403f805d00f631f47668c4b15fa0c9463b86eb12f2159c6808b009a4331f442880229a03439c8a84cc9914a55e263ec36d18962bf46988c77184a081c21084470dfa1ca44138c63947226548804c4b99da395430f833483fb07f43814a578dd643ca485c4470ba216522c8c36f077a0c9419e80c918ee081c85f911f14ae36c41308331206e2af4566890b0b2220ac703872919522ae22c8cac9007e28e44ca889b1572111c2e8859092171a640248c8f109a2b1244dc75109311036206900086a70aac1a947d18c4a33ca3c4c07700e6197a35fc4331cea119a33cd2af237a3eba32dc4530065161e4128a331962313c735961922ad11b6426806d08120e1c2368775043e030c96c8e4526222d1402b82392daa2dea236d4050813184c4268847182e11b4204806d2ca658c435f8ccf0df6161c32d4409909a10244238c15105228cc676861310aa305c6708b928c93256c5e7446d909a211c60b84090c2611b43aa87530eb2305460881a916c2297c3248a3319da215433c446d909a1354236806c8cc31cec5b046498cc208c4b1b446d8ede1352204c84d08122dec29b86132c6e08b4324866125b2305c32d846d1829196e4268bbd2c6e08b4111820716f6030c62588550842002c08783bd0cf229244dd895327e659244858b448a6f01b45b0837118291026426865b2c6e08c411786490cc201b40d4840929e614da32dc367109a196c60a806d0ede20e416486bf0b124f04b2d465b832a21344119637046201e433084ff0352102437d45378a6e0f3c96296368a6f0d9c1a6446d909a0cc4a6a44098ea613521ddc5370cce1a8a177c3bb055d0b0e2df919d219a165453b8055011e01e423682c284e3260c21941a985de10246088c170f5a2fe43da87b31752305413890290352196c4128a3319da551a32dc7290e9a2d846678da916f5122e6588c630e0506a68148bbd17f2305c5928a9d17be1af46d48b7b03521ca43a68ccf16c106a64128cf11cd628cc1db83c91962259446288c9234e23fc4c181a9081610ca138cc170f5a2fe43da87b3182a2fb45928a9d15ca111c7338a0f18421c046018b610e5213541038c1d06ee0c545ef97a5147228ec6798e73191622ec1e48271204e090c89b853715b619a46dd42ef8812305c60a8c1117da12243a58825146628ec67688bb09162fe4a3b878916f60bbcb1b870117be5e944ee84211c5632141d78c7d1d722d145de865b27790bbe5f6874b104a28e46458e73040e08bc5b08377062a469413882ef10a2))) (q (q (ReplayFast.packedGroup 6 0x4c3c036415982b2048c036876f0ef22ea466e89e3190905665f68bbd0246040c0368b7b248233ec16480c32b561af4266857d19622784642412382062fb403680710eea048c5de975320521af40ac947f0f7d0566038806d02060562091c07100da040c091815987225ec2091c06d168a048c11c8b7a824701b43ba8d6b020701b409185db168a05645bd823900da0e1c081806d02365aac09185d70bb61d8c02b96b682b301b408187630246175c2ed8057071a5ecc08d96ab2d6d040e09185db168a01b40818b7b047230440ac8c17112a1eb4b298bf882b301b409185db168a040c5bd82391369040e3c28bed0246176c5a281d91806175c5d485731af6305cbf88bdf0206048c5f685731af6175c5d485db168a07646018c172fe22f7c0368775199e552a091cbed00da2ef409187790b96178c243900b168a40a4a3f8b7b026a030c75c88a11c120acc4f041359b8a2254ba04123977a2fb4036812316f605641c689e313c226ec67681350bca07ec60b902919c221745c983af10aa4fe45ef86bd252107ee5de806d03e656acbac807118222ef477f857d01861af209ac12316f62ea40fd8bec824704d42e7812313c629241d28c172052365a1d2cbcf17522ef45f680711822046c29e8df327a1048e5d4806d19ba048c404413597522ef45f6806d0bca04d44f189e119ba33b40f9963482b32ea45f68b7b03f605645a241fb80da04642e781fb182253dc51f41fb9b8a27da0accb7b177a2fb403694f71806030c5ef86bd099a55d40388159075e277452489bb1d66316caca8bf882b301b45bd838d2c8a4fe45fc4135968a2ea45de8bed00da53dc06186bd099a51fc0389574825f2fb45ef97a51be9048e42c9029177a048c5f6876f070e04bc0808a2301861af4a3f412f870e594c5d48bed0ede179408c88952b7a27da091cbed10b2175c2e585e3177a40a4805947e817b214ca3b400780de0cc40918c15000e012434c8d31077a0c9429b833d03f62d841048fd12af62b9401581750dd633b442e84f302fe22b491589d7074a04bc31a86df2c39001e091806f182a0cc41308159017a535400340bd82b2098409181fb00561bac4b08ced077a0c945f68c8f10ba0b4427988ad08da24144bc8135017a00240f69548834f10842cc4159824601bc60a8d3119da0ef4198885d29aa3c5209acced077a21740fd89612a1231ec0f685f9017904be0fd802b19da0ef442e84f305a21bac4628123064a0cc41d2897900923f2c4b640bd83f633b416883bd10ba13cc375802b119a24f4464891d115a24144b0832504321e8c15780bd02b202040d387ba800f0c9437581fb005633b41de885d09e611b44bc82d1119a24f434c89611a620cf42bb905b025e17e40038abd0ae20aba097c1fb19da0b441de885d09e600ac375812f02690bae2a6852d101d07ee6988daf024601bc60a4175824601bc37589611a6233b41de832510ba1e743da84f303f615cc0ba862505d63a8c1a08029115a2334472893d10820dcc60a42eb82ea258467683bd00de048c3ce87b510ba13cc37586250056233449e82eb02aa17e448f88ad11ca07ec2b987ad1a620c94198897914ae098460a804915ca14dc5fc874d206e0cf452f8413081a03244208a391216265483e8ba882eb07ec2b98ced077a048c42e84f30f6a1bac6988331077e2614015817504c20dc40248f1512db1a6482d4175877e261467687ad077a21743da879d12c205d21dfc85900de1feca468bda83f701bc0fd8123182907ee4b6812303f62ef20bac3bf02ea529c17581ed232e24e21dfc02b19da1eb41de885d09e61ed43ce86eb12c20c9445688cd08da241448f893d12f2086417580bd141507ee4c2802b19da1eb41de885d09e61ed43ce86eb12c234c419283cd077e233447f8935123e0bac0fd833d06e208640048a0b83da53420fdcced079a0ef442e8961064a15dc067897902b2069c0fd498599da0ef4091885d09e61ed43ce86eb12c234c419283311d460d041b3837106e600a40bf8f35115a2334464890511ca24f44208577019e25e40fd83e315ca3b748e28c0283f7542463d8c7d03f525b667683bd02462a82097cced077a217431284f30dd625841928d3d1895048e67683bd109a04bc42e81230b221e74498c84b12611eee87b95088b232f648d48bb6824734c41928ced016a04bc61a836d193a0ef442e8f150dd613cc63b82d100d6282c46486990ae6416c0918ad9074a25b43dd412399da0ef442e8d31186a0db478a86eb064a32742798c7705a2233449e89610f3a048c175c3bd064a0e9ca5382eb21ed048e6768d31016a30d41b68c7705a20ef442e8f1512c20c9464e84f30dd622b447288cd127a0cf42b9879d10821eb434c905b123e01ac4c285f912f2295c0f881231eea10d401c859082470ef46988ced186a0db463b82d110ba3c544b08325193a13cc37588ad11ca233449e833d0ae61e74420891f14ae1d344148a3d117228e464588c712461b6c18a8f9b080a0f940918248989711b44bc4c35825e2164037884b28a50e963758ced077a217431283a52e9115c667685730f560ef43d1885d0c2613cc34c86eb1a620c9464e8c77067a3c5482c905b01925d242108fbf0b2624742ea83a5000e00e4554859104310e9627986eb12c20ef41928c351a7a25e2097c0b5109a) (ReplayFast.packedGroup 6 0x1c459080a3013e028405280a90fb63df419a8b091cca0d9c30c823d04de1ab211cc23715f21d440318207059108de11b8063081a08e4561440d8eae081c13080a3013e02942068b1d0e4608f47338afd00da426413480a916022ba419a8b0906ea37cc137ce3b04dd103658c87570e9a028c04f87230e3e08f43de8273081357cc844423780c6081c1308475046e2c647338409163a1d34164c8251472322c164440995fa2c0405080a500da213405483351612185433286a513c626ec93e93cc85930ddc803423788de1d5c0318261046e2c740888e6704721c8437d81ff20d65bc411942398fb62c9211bce6715fa11d4580855f00c63b8c2378453040e028c04f823715e208c4114807924460ddc4148a391462322c492826f0b4a08f407c846f231a4dcc3ef423780c6081c051809f06e23e1451c8c8b04de08f46ac8b2480c708dc5788239163a0dc402e807f00be01f402d807b01fa5594031872908122c641648757104e28e44ca8fff2201018e0318b1908130dc402e807f00be01f402d807b1fbe3b3410987470819018e1b8805d00fe017c03e805b00f603f4ab28063059301fc03e807b00be016c02e879b1d9908e602e807f00be01f402d807b01fa559411c8b2100e20b221fcc87d00d908e602e807f00be01f402d807b01fa559403f807d00f6017c02d8e5b275108de07e8239163a0fe41a7835106ce0ebcb0389731ce608da1fcc239163a03f41fc8237846e371458c423780ba01fc02f807d00b601ecab287fb019608da1fcc3f915d2032404f80a1143223dc6f24237a1121e6c394823687f303f411c8b1d00ba01fc02f807d00b601ecab2838f02ce0b2658c879b1cb62c3211dc80310c908e61bb82390192017403f805f00fa016c03d809f014208ec7668ddb147628f468c88b9025a2ba472c829b875e581a11dc8291472265438086fd08421ca43ab910084730ddc4148a3d1172452cb0342378dfa2c3207ec239108a2c8407e8b1d06ee08dc586806316321bec7ef8421040e10343a88af922ee39845808afd1b5a187c14d40639f4a018a11bc8451642340407e8b1d0e8e0fe207ec845046e2c8403f807d00f6017c02d805d1b8a2c6415980fd108a2c8411b82391b8a2c64584826104762be4541840915fa152457482c912d510261308239108a2c8411b80fd04762be46e28b19161218a44b5953515d227847fd8db9160108ee6e28b092d3201542908b011cce2bf43148dbd2a6903f611b823904c202a4a6c8b19081208ec3a1874f161a03f457c440986ce0dd441e85e115d108ee11b94d91632211459084092c0e0edc2664237908a2c8403f807d00f6017c02d805d04762c6411b82b38f5a3b3211bc23704721bf211dc23704763f7c586423b95e22114590823b047a0acc49586eb09990ace10980a3013e0da4137423b8472444211bc23904c201fc03e807b00be016c02e8a29090e3b3411b823b03fe01dc1598b190fa652d439244cd90a62bd2209c4130df5121e57882611452121c11c86fa890f081c11c84131632121c58e849d9096004a243c37100c5104e3e988510f3213dc92c8fd680c71d340318a5e881b209c031c063200d102611c80a3013e25c44b9892d1ce642248ff827687f30ddc11c80a3013e209c51c8c8b222609da11cc84504710b2630c829b90a22c1211ccb21059208e402e805f00f601f403f805b05363b343ad8d00874b212457a42c985922c743ad8b1900ba017c03d807d00fe016c14d82b31d990b2602e805f00f601f403f805b05363b3439483a51472322c1649006877f04543f343a580ba017c03d807d00fe016c14d911b1d990b2639486f5105628e44ca91010eba2c64159c7ad108a2c8214dc7550eae2be4394829b163a027c052882b1472322c4ca90071fb2127214dc75504730ddc58e4223951a1cfc60841fb8e7220920acc00706e2397a097d1ad0d4d048e094819f0259046e08d86250c46233208dc85d07921edc466410380f24ac46874013802601b40818487182e17740978c11070e58841fc401380da048c009961f16f5004e091810300da1dbc00995f71689004e081815902461e1460b83c50662046c036876f111e0e1c7148bcf177a0dac5778b93021e004c89f8bdf08423f5406141598246594c036412380da0e1c03681230ec6040c0ac9381043e30420acc88b1071048e0818123179e171c0978c1102b207ea097c12f0205048e08d80c30d7a2f7c5fc8c030da22ea439795ab177a040c036845d143e01c444786770eea3aec60b8b4500ae2dec30f812319fe32e44db820718ea5b6414e41599932040a08dc1030446222c60b8159023630442e9806d047232bc3d697d717f108e608182231116305c0ac8c1100da1dbc1fc42238206174c0fdc1231075056608185d3025f5f140364123870e01b2081c06d02065e040ac81231822040c5f6806d180607ec5e7823917f21dbcbd386fd0df62ea4111822d08421104224873500f239c407389950b2627942048659025d08e6091811b108a048ca1c41fb82b2048c608806d2f8602ac3b7938082b3048c608810317da01b41308bbd2ea62f7c266815903f6300cb318bf90e5608e42438ba92b5614f475987b12c9908e60918c11020601b40ac9663270107ee03681590722040c8c84159968a2fb403681fb0ec60a6c0ac41fb8206)) (q (ReplayFast.packedGroup 6 0x2a458484011be6382c4f18af913a233642f18cfb1106079a159c12516420a6c580807b00fa017403f805b00be09cc52d8063163a007c57680a105662c9405490c116125fc457c42b380c62c7400f8aed160a21342ed8125046e5fa20f3d0a703cd0a6e0318b1d003e2bb41c38063163a007c576807f00fa01ec02f805b00ba0acc67480ab0ede1dd414d8b2085670acc584827300c62c7400f8aed15fa030c5828615081a2be41d29535161a278c4f081f3137633b459091a72352365c06483af095e2bc2206c063163a007c7758aec856710340318b1d00f601f402e807f00b6017c00f8aed1116223c2e38b2116323cc4159440d80c62c7403d807d00ba01fc02d805f04e6007c5768ef91dde339457c8ecd15fa030c58283a51e5e2c221d2c42d00f601f402e807f00b6017c1398a5b0e5e007c05286152eaa3aca14dcd011d9909ce00f8aed00c653dc58e41879006165c224801106a1028e0038cc2813f187c6fb4063813e2bc40318829147a22e4b03818707620e94590409f803e2bb41bf809f04e62c24031829b014602840528a3b147a22ec45c960708060ebc1f1856b203e2bf45808df3066910261bf825526b61d9458f44018cca0cd214dc0631051027e574801f15da018c04f80a105362c34aca80c91a390a6e5748063013e028414d80f905f734cc095429b95d2007c576837f00c6027c03f807d00f6017c050805b00ba240452d96151476346409680c9069a018cb0a8a3d11720a6a164c7451055018e00f8aed00c62c6459282c92aba2c42164cb25109a0db4578837915d20b242008b01203e4abc1f893b310861b8c590977905f5100619a836d15e20b24584801f15da028405286650d56278c66c8d0d23f2378457c8d031619018e031836d15e20b24584801f15da01fc03e807b00be028402d80a500ba0cd42048b010cca1aac4f18cd9239a03e448084008813018c1b68af106f22ba400f8aed00fe01f403d805f00b6017495782550803307452d406386f22ba41648b090142029451d88bb0d5654d433183350c2a199403142fb85922c241b3801f15da54d44f189e11a1a33b46f0885d161a0ebc65342c985920de457442c986ce09cc1b68af084e7007c576829504de09cc1648b0d199e007c57687290eb233244124273803e2bb4137827301920a545808afd0abe01fc03e807b00be016c02e82fb241610842008ecd081a1ddc204440d80ba017c03d807d00fe016c00f8aed08023b3458b840996321eb43cd8b21108a2c52200c7712e5d0bee00f8aed0e522c5c58c87332b7a2c42139cafd003e2bb414a8b0100fe01f403d805f00b60174aca8ecd059209cca3e42c995fa2be43a28825085a318a139c22b0442177c0299557028e01e407c81050a9e10dc26084b90e52196a137c0ef254e08ac9954063a0de2bf200fcb2504de007c58e807b00fa017403f805b00be018c52d873b104a007c58e837704e62bc451e88b91476346451c8c8b00f601f402e807f00b6017c0318a5b003e2c7439d80a3013e028413b823d08060f8c1ae8365070203e4b7a4273964a01ec03e805d00fe016c02f806314b6007c58e873b02b2213c57a426f90862c820dcc5db0dc6390c0dc9656803f007c590812590862c9200fc06304c2007c0928b0104de09cc054806c84e72c645848273160a030c3d68f91161909ce05080a50c32199435487ad13c22c343b68f911b722bf2137c125160201ec03e805d00fe016c02f806314b6028457c823716125fc419a4125824a08de0548b24824b2c2400f8b1900f601f402e807f00b6017c0318a5b0e6e028c05283350c3254d44f28e73100e08dc4c9892d003e2c6403d807d00ba01fc02d805f00c6296c39b80a3013e02943d68b0d04de2be4880849b08421c24092870084df08dc496801f163201ec03e805d00fe016c02f806314b61cdc6c6876d06ce1bf41039006846f007c58c807b00fa017403f805b00be018c52d87370146029450c88070196212c5924187878a581a092c20704e5007e03d807d00ba01fc02d805f00c6296c13080a3014208dc578812506ce0dd45748e9515f22a0c39e916315fa030c582801f235229245278993117210041f1901f2a65007e0318261075e0edc57a801f07de2c92092c23715e2018c13081252c0e54841d783b707c62bd400fcde31bb244b467e81ff04be554ca5d82fb075a21540c3801e824b08dc578807b00fa017403f805b00be018c52d897112ea22ec09287290e7a2be46658d6b1612216405080a5164a175c356884d2ef104964c9892d11ee2bc403d807d00ba01fc02d805f00c6296c051809f0142401c13b8207047a0e0c644834f01f203240928ae91d2a4abcabb423780f601f402e807f00b6017c0318a5b04c20cc41b483c52c0e25c449682371d9a1cc48384237878a0da4b03896f19da25c4496885900f601f402e807f00b6017c0318a5b0f2a081c803873d15f2365c3098ccb211e030cbbc40fd8872163a031c23701fa2c74031820700ba017c03d807d00fe016c7668747059108e641286150ac2366207ec0fd00ba017c03d807d00fe016c11b8ecd00ba01fc02f807d00b601ecab287a3164201c43cd8b18846f018c10380fd0146027c052823715f208e458e875504de2c64065874f081209cc11e872308a6538c844426f84722c740318207164a) (ReplayFast.packedGroup 6 0x4045548abd01aa0c946d98aad108e0dbc570862903a9029603f8ad12156171c564875502022aa46748abd1b1a2ae401c803b014a05944de89c1132a23f419a8ab101aa04a41b78db315590cd603f8ad1007200fc0888ad90e9e14f455693c3092d059630a856100fe2b448a0857d156210840888cb315b21d3c55640a580fe2b446c68ab9007200fc0528e570931029603f8ad11b662ab43aa90ab0b8e2b240808aa9007200ec34f407f890e059403f8ac1014a0cd4566872f0e622ae4b258aac866b01fc560848702ca029429c8ab90e7a594c55640a5866a00f401c8df9140624cc2578acd0ae202946fc84af159a2804156848702ca01fc56083871df22ae403f8ac1090e059401c803f0aed15c66fc84af159a2804156807f1582121c0b28039007e2ac42b8964b071a2ae42bbcce520322af22b8c487156237e42578acd13f6347c0b2807f15821c141c18d370aee33942e58207157a31cc55c44af940624cc03f8ac1090e0594382803d007212bc5588df1155a15c413a85d3840e15de717838319ca4aaa2b8c16500fe2b042438e2f155237c41ba8aac895f280c5008d19095e2af4243816500fe2b0401c803b1f92594c5548aad01aa5242257c933090e059403f8ac1007a00e47438ce50ece1dbc1b38ad91c1e2ab2243c57115522b74572884d00fe2b04243836d06ee2ac4556810d2c26407c9d083ef14de476455a884315721b8c57087392ef24fea243c57115522b742438ae5007a00fc2bb8ec9159a20a451c899513fe174c556873b095d174e0b2807f158200e401f876b14de2ae439c8df909361b64298971115a915de2b88aa900fe2b04b098ae48ae32b741bc82fb0ae22b2217dc0390076076417d457180fe2b0456e8ae5090e15dc1bc803d007e3cb442587bd15aa1b642b8457795ba0594572848706f204644268ac500fe2b041f183f307de0fc455a91d9002e210c5709347076e2b242a68ff70b7a20a49b28abc8ae3499c38a454f8d1a5082243cae515b21ccc2438c1c8a6f0de46144487807e28e44ff8e41090d13de24490f1114a3dc2266c67d2049122e1c28d3a886f15549644165886e2b842668ab102ca2b7403f8ac1007a00e42458acd09ee14dc556873b15ca21fc56c8e0f191628e452f4537899a2ac42458acd086e2b84117886129a513de56e836706f20ddc5548aad255e0a549dd80e5115e225a245c16515ba00f401f8c90886f059456e803d007e324421b8859099a2ac40b28add00fe2b04566848b06ce0de41bb8aa9155a403414a889289172b3421b8abd02ca2b74572884d09162b1430f8cf3076e213c55a448b909a2b1430f856102ca2b742668ab10e521cec556822f1052122c519443782ca21642668ab100fe2b0427b84368a4316fc35d443782ca2b7401f803d1d922b3421b8a3b1a3228e44ff84cd15621484556873b066a37e2290c039007608bcaca92a7019204a455444f795ba0d9c1bc837715522ab414a901f0dc621c444944d5845e5f52266c16515ba2b944268ac5099a1ccc56c888710fe2b24570861906da365c5248d0d086d1336572816515ba0db44138a3913fe12be6fc86d9090f212c56a4437a09e0596572888302ca2b3456c887d0f5a2b821d2c52915c612020b2c03d0072059455683a515622b94426887d0152220c5628ae115922b6430c873706d255ac6cb440d90aa2b121d2c3a515c2100643e8ae4874b0e94572884d01522b1430c8ac8874b0594556807f15822b94054888315922b641d28aa91dea2ae43b685cb1ad50e960b280a900fe2b04af68a832e2905963b78165199e2ac20b2c07f1582028455e81f315c21dbcaec8aa92b9e2b242e3963081431704b18407f807600fc0b28ac50ace01fc57280a1046e02a42d48ac919b2278c1d2887d11062b8456c86190e56388c39b8acd15722ab4af58e0915510e960b28ac50ace00ec01f80a1046e16a44e28cb115ca02a4564807f074a2b34395872f0e622b6455c8aad00e23aec9858f0115c22ac455e8f6315510e960b28ac50ace00ec01f80a1046e16a44e688fd15ca02a4564807f0072594c55687370e7a2b6455c8c550723157455440a195ba0e44570807f0e5a2b3439d8aad0e722ae40b28ac501420e946108abc874b166c8e4861f138a32c46768df708421c0c1178d9715610e464218ae480ff05945628567007a00ec01f807f15ba08dc2d489c913fe1c4419ac6d915aa212c57242378cca08da03fc165158a159c03f42b395c21eb4566429b8152004a050c72901422b3436891490ace09ce5628165909a2b92050c0a115ba1ca401e803f0ece1db456c816515923dc44c78c75124a1c4440d904c82cb028456e876715b21dbc0548164846f2b240f3c0a915c904962cd91c8814b4f6455640a18e0a208c26a8ac50ace1ca403fc9c3209901f6205898112f6133c3d1843280f72eac30a8bc080c73d045b6405f8fca0c8202ed1d92771016e3188f4c804f007c01380391885007e19a81e7024a2c8414d8b0100f601f402e807f00b6017c1398a5b00c62c7400f8aed014202942f782371612100430c86a913c6278470589bb19da2be49888afd10ba45044e383af257e2bc211bc063046e2c720f3cb2515d20acc57e81251642018c58e827301862c1430f801f15da0e4403d807d00ba01fc02d805f14b60a6c58080a1014a)))) (q (q (q (ReplayFast.packedGroup 6 0xe47e54677803e00e481b465b803e416a31cc03915b518d601c88a68bf300e444f45e78072228a2f0c0391139177601c801f1865171e01c801f11a9168600f803911a115de01c801f115115c601c801f1195021e01c801f010d14e600f88ac89ef007c466406b803e01aa257c01f119112a600f88c6892f007c4624487803e2baa206c73d1999098eb60826316a910063d18bf717765b7cac586f687231e6427c94b4866b1f8c79642fb902a3aac18f427381321f842a69442846f0d84890835c82cf059c2c741e797ba2fdc5dd85612b1632e20ead2b122a1059e763844c822f322489683f3022d0596a17835c827b490ca5d41258e762ff2080d31d00f103165ec861f176d02b65a6874d176d02962f391a680ff19f43408016807f19f48a7403995ca01fc5688039014a2b740808aa9007e0d9c1bb836d155a2ac412a97d519824e74137930704422b2400b8105015a5a4a01fc03f15822b944268ac50ace02940628adc82032b944268ac5007e2b042b380a515ba0de4062d0eb209900fe57280a515ba00fc56480c515520de417d40c580fe2b4401c85c30dc62b1c02e403f95ca01fc568803919be4e3c425884315aa2b844d3879d15b100f68ed84a880771f7c999403995ca00fc55680c51582029456e807f15a2049401e8ab902522b3488d803f155a0314560803d157228ec68c807f15a2040456480390076266c1c8412988ea41b43ab87ed0e464d84b37403d807e2ab401e8125814a0ddc56e41018cfe30e201ecabd024a00fc556884d158a15840528add007a00e470187511466335c65882070afa10842168701159900fe0628ac100fe2b4401f8937157100fe080803f159201fc56880a515ba04a456c87db0e8a4edc5664101807e2b2455e884d158a18540528add02022ac40628ac10ac201fc5688d9d281a2aa2094c0a515ba1d2c27b40ad814a2b7403f8ad10e521d7c3b28ad909ee2ae201fc0c515822af40528add00fe2b4401c803f0cfe30e455c80ad0e521d7c3ac8acd085a12644ca8a390c7102b655e80c515820404558807f15a219fc61c8ab9014a2b740948aa906e602b2094c5c900ba1fbc91740ad909a2b142b0807f15a200e401d80d5015a10b4566804507e65f4a080c0c5158201fc5688937157a04944268ac50ac2029456e8039007e2ae4080857d137a265424c87290e8a333c5664125909a2b1430f884315c1040603f8ad1084210b46598acc818b166c55e80a515ba47244a08a3b10522af41b380a515ba01fc568837706f20db45568aa9156203149ad8ab9260e4e644fa40c58b36029456e91c91392265403f8ad1007200fc0628c6d159a1d1480c40c5814a2b7455687512e4902960f38ac9018a24940528ac10076473413940c580fe2b440628ab9020202a409e410191e601fc56880c515721d8401c803b15920404558969907062aa42ae8aad15a604d44248a208203040455e88f3018a2ae403f8ad1007630ec84e8aa8820323cc03f8ad1018a2ae43b0803900764c442eb8e45155a35ac5548ab1020215745644101818a2ae403f8ad11486332c4448ad915c21eb46cb8acd0c26423a062cae50202031424480a5158200e401d803f109a02a45628ac90ace08dc2d089c9139a265447e8f710e821d3c5668aad066a5acc5588aa906d638d2080c0c5014a2b0403f8ad1007200ec01f8ad922122b24572884d11063df45628fc306ce159c11b8aa90b42273447e8e34818b02945608039007e2af40628aa902522b342168101159204944e4899509321d243a08aad0cee2b62080cabd02522b3421680a51582157c01d803f02022b640388ae1239626dc49285a1046e09ca080c03f0a7a04046e94129818a2aa403f8ad10dd2059403f8ad1018a2aa43aa81292bee2b22094c07f15a202945608abd007200fc29e81011cae125a080c99513ca37cc13940c580fe2b44062810106ea0dac55693c1156104060628acd02020dac5584101957a10b40628367014a2b042af807f15a200e401f816715b21d0424c8101131d03160528ac1157a157c03f8ad1018a2b343aa8129156204449e08ad9155a27a44e4904c8253157c01c803b01aa04a44798101924a4132062c0a515822af42af807f15a200e401d803f085a02b406a8ab1018a2ab4bd98ad90e8212644c789250249031655e842d014a2b0403f8ad1007a00e401f8749093226444cc8cb1126637dc707943315b1029603f8ad1007a00e401d803f014a2b340808ffd157207545548401155a1d241ba80c5157a10b424c899911fa24cc2ae8e0f1592321c56c40c583aa2aa42008aad06ea01fc56881011ffa2ae40528acd0e9200f401c85c11a722b640628e0f14a22b22200c07f29ee2b42159c0d5151d075603f939115a10406200810102cb2b644418ae482030acc052c07f15a21d54052816510660754564888f11161144a3d8ad915c25f4c804872106ca1f9c08041d5814a0e0c558807f15a24e445548db3155a1d5484c8ab9007200ec2ae88f511f233b44f48ad900e22b846cb806f0c3210340054165814a0e0c558807f15a24e445548db3155a1d5484c8ab900760ce474385c7157a2b2461d88f511f232c44f48c4515b201c457041018f3a2b52052c07f15a204045588111014a2b144288b2720c1040603f8ad10eaa33a40528ac510aa2ad485585c71592) (ReplayFast.packedGroup 6 0x2a4426977917d60344b0f8b79228232c44f0923d140d017e42680d1107e2eec2b08ba701522facbbc97dd00be52844e28cd91962278c7118c0f2c82220cb15957c80bf2f34054884d01a220fc5dd8ba717d65de43b782a700be303c6fa89e313761a6c6fb483f907e3f5442680d101422f342b380a92fba2e9c3b792a310dd20fe42680d101422f342b380a92fba2e9c3b792a3088220fc437d4a119b2278c4379652907f028441f486f81522fac42680d111065f64607483f8ede09547ca45f5896a16622a2ca5717cd09b6000826d1d72220c06885f50cca2f9c42585448beb09b475c884b04da000475c8883179215163ce8b1c86c70edc930435586261012190c0cf01ae233209cc76311060e1cab182552f022b4cb5b805702720c84437836284db2134009416da44252ea000c001163a212c75c883f00022c7458c88ed1096579c90b4001964a23b4af38063164e23b4af38eb9109e335400580d102da20dc5928f791f4e2c7c58c882300de0c9400088f50a8a2f04338866f04da3a8c6a5894f0bea18941d083a707ca2bb2136c8370bae2e6c58f8f79166e012c5e089fb12de034475c95e71f4e20e43fd820704262c1c5288acd07c626bc1aa83fd0fc20c24136918d114e2c82566cb9b17822c7c331887b159a1ef45908a3f1c7d15162eb8b170cd2199c5919043172e0f94025854482db23b4af38b25164e3ae40688d83109e394c52489bb12a63d740b68b171e8254045d54b27909a3aba592d24b16312c8e58b934716652c865f18b1717892c7e5a98b17169d2c765f28b17178d2c6658e8be70f3a2c645f24b1d94ae1e7458b8bc7163321444258eb8962f199458ac013109a0342476c01311da1d9c3fa4ad5809614ec2a2c54515a923b6476884d01a2199452b884b25e123b64768eb9290e1d6c3aa90c7182123b64768b1197ce2c363ce884b17c923b6426884b0ece2f943d18b068ffb1ff48a24147aace051a2a5c385020a0d82075c053071603ac73c454591da171a239c4730a9612fa053c053070a151403c80a708720a7c126810523d50a7e14e82d9053d151622185450981284e3d48a1296131ddc58b4b05a30a2272068c0131e76004c0688bd310965b6a580c84b2e250ace1b782b28d2b1a54a304afd8f62222257dc88300252be643e801295ef1ec43dd4af58dfa081c61e4af38a7a00ba578c2690b9e58c454181b901ed2bbe42580ca81a30344009888317b221f46908bdc95d712a43444ae983b2391a068c0d1002529663ce8a1390a62f5a068c0a917a22ba4038876717ba2bac59a8f33076e03445df8e87175a5de442e8a4913763114b1d8b6a81a32ba40388bdd1e6602a45e88aeb166a07643b3883906ce3a744258bd7104629f4b29963b16a22dac1928a1314b22eb447a896f13c236d46bf8fef0a7641140688aed8b422602575cff515d32f64572c84b15c72f5c421879d17b91a46b568d9e85e7026404a869083f307d40fc82f295c352e42e34add9f2e1bf23c7c753082506960d2878e95b7420484b951095b344c40f18af311210e8e80b8e8f07461d743ee978c95ab07641ba855d26a204b2568c555101d2b363ed8883015235b47c3880e9593463c0db81b506bd2b1e33186111d712b161a387009583212c9b142f7afda2d0a15bc01707d641cc17b80e703260adc1d642f785ee43f473b8480957b023caa9922095733aa491d80c92a36443a55ac1ed04352ac62ed838f0d152ab6421801295535abc2eb80712ede4c52420c1d703a2210250cc0990fc25a42165c2cb14320372550c22123692a36047859294f7026404a96a894af307c5e443498692165a52ac6570886547a3a1ca570e86295252bcb5b0e622ff22abd661201e58442ab4a5188921c0a51fcb9b0e7a2f8a40bc22d19510a9e7be88830fb60a9cb9c851d102d288e8838812943f08bc920838d1966162c1a74a1991c612ba505c0ef0702170c44249af87e226ba4fbc5bd202527d6126955a93bb03c4991807893af34243ef8e91002d27461bb8e02939f546c2da49c383a20c4a4dac5d90b3126665e685bd17d52616082924693031eac3d4849692f72fa45e58c150cca21345ed496d8c121814375861b095d24f6ab385b49257179c2e3490b97aa367c5cc490596d2159c5b548d59e162eca468cc25178923362f0849691972fcc0388bf68237168424b401f803e046a464c01f14f511b600f846c8b0f007c91540398072007c2c348c78072007c64148c58072007c7b648358072007c41a48ad8072007c7f148018072007c40042858072007c1424047803e00e402341e58072007c0f2478f803e00e43c748a98072007c69f41218072007c09048a7803e00e4bf548a3803e553a450c039269d227e01c801f1ed5227600f8c52911f007c591488b803e00e481a43c1803e00e41e048898072007c8ab487f803e00e457d4871803e273a430c039003e314201bc039003e00da10bc01f042d215600f9748908300e400f9716907b007cb854809807237523f3c039003e58723dfc039003e58ba3ddc01f1919003e01c800e862700e400f83128f2b00e49e44637803e18da3c2c0391bd91de600f803929f51d2600f80391b8d1d0601c801f1ee91c9601c916e8dd700e47e342118072007c10846bd803e00e4909468980721a22354c01f188d1a9600f8af68d3f)) (q (ReplayFast.packedGroup 6 0x33644fe894d1176236c2be8c4f2c324734300860307765b8420588d1178a2f0c6c3819d15ed16761c483870bf50486009884f041e004c4418d3719aa002c136884d01a205a491e8e9d0b3a3e9c3b981208bf7004c42681690c5225545248a4f137622e42fd8a67078a1eb4b72495590ba365c6e6944691fb212c53f42099f4e0822107c0130fea2bc41078013109a03440b4862912aa0d9c6c688fd2c3e0d8c8d48a4d1176212c55b81d906ea1ab48628b5a92ab23f40b4820f00262134068857307060394959912d00160f8c9a3884b156d23f6009884f02d2083c009884d0c52394c52489bb0bf605a43148013109a394c52489bb0ae6212c3ce8880841f166c009884d01a205a491e88832c761d9c75888391f920d9c427800b041315cc6898b1b19aa15843148e531492293452789bb11ee22ec45c812111b615f46e085130cce108c56a8b2b185e313cb0c888a824318a4090901b1c8d048619285610c5215cc4ce83c5137237ac5248a431a962ca459780cf1376253410782091b8204842be48ed8ac229245218a4d1376253445d857f0c06382491380b101b122d65248a4d137622ec7598e0916ca3f7459548a78f72125a397c0b102e6055a2c1cfd7017105a62c181690e5e01b442c88952ca51cbe0b48b108b0752b40b4c72f0ae6229c0b497cb018505a639788a70b961dcc74e88592fd22d4c713838316da0e2462e8b370ae603446c18561133a29244dd89530b0605a4210820704261c0c5f048a797da220c2b988a7018603445e0872f0ee6315441c8b370706213c5b695372e99229e3978bed110634e46b684a71abd1cbe3978b6d114e2cdc0098573109a22d2453c8a717ce004c4418ff50ae6229c5f3801311fa21346c1888317362f844768be30eb63d7247ec8830b9e354407b48b5a23a0342397c72f114e2f9cb1d80128e5f15cc45a80c317c603446c188a700262e6c5f088ed17ce15843978573186e2a04441964116a638bc59b979900960dd44de8a270f6e1ee44ca806b2f3923b65e0826d189922d65f08dc51861229e5868bec90df2cbc5988b392f1e2cdc30a95c890db2ab402e461d9cba13eca72442f885e18746fb486397765de4759483fae9e56b23ecc57713651dbe25483090bb91d3e29f806b13651a6e29483610ba7071404440c1a562166202fc5e11139017660b85d3018201740548beb109a03441348b432b42017c71385cb06ce0e0c5bc8f912ef22eec2b089b92282035433189c111fa273a02fc05d0ba6030461080a917d601742e9826916862f3402f884d01a2159cbee95a12ef22eecbb389b913c62de44dd8cd90706271c7f88e2d019203e4307d595248d174e42580c100ba02a45f5884d0ba62d0c30785cb0bae5f74bbc8bbb201626e45bc95e70706220cb5e460f81823a749f345d380ba315404d405f80ba4274060805d00be3a4c054805d0182174c441805f09ce2f34ad08c0f109a331a02fc5d31106017443680a9109a183cbbc805d0ba6220c733805e8c1f02a45f58b43179a2134bee85d32b42220c60780c100ba1a9c4f18ad3198e24b45af8f9117ee026c82a93dd0fca22d48b445d3818201740548beb109a3dbc7fe977917765f745e685d31686579c8af8b788ba73fe402e435783fe097a060c05d0ee61db4bb1405d81522fac42680d1174e017444180c12fba2f342b3884b109e002c1ab8b5f0ba61ca43b3875b17ee5b7c60094a11ed227344a0823d11fa48945bc8d37191203e40f38b430bb645b22e9c357109e002c4258c09015203045e6884d01a2159cbee805d1106579c5bc83250aba3004a2a915c8abb220c05487db1ada3a446e1839b88f236221abd23d00b9079e025855c8183017406087e323b21f8400b8883015221d40f387750ece3f2408a8c6f19fa540a0f3c05d11062e9c42680d10152079a060c05d11062e9c42680d1015203040f3ce872d9220dc41c97791776173c5a195a103ce48f45af41e786ce012c79180d52b21030602e82591802212c60486d9110602a442687290eea1d9c06088771f920d5cbbc81e686af33941ab8c6e818301743ba87670e520964600884b18121b64427800b110602a443d91d917ee2d7c7e480c116f2540c9ee8a3719ca451c4aa8421274503067e4838319fa339483a80c084b3220c054875b0fb63df468487212cf220441418dc283cf079c2e9950280bf3d7c431405d80ba017cbb1405d974e303c02e8c010e6a02a442680d11096302406586d904b25f745e694550ace37fa12cc84b01522bc49f3405d981e096402e8bf7054f1e6c4314259974e02a45f58bbb109a5de460780d104b237d49c88bcc84b303442b089e3137615f472b979e80bf303c02f8b5f174e02a45f5884d1686568412c875500ba5de44b5425986ea02a45f58ba7181e1d3c6a6884d01a2300477a8aa50c265de45e68ab9247623e421094dc80bb017c5af8ba7181e1d3c0548d4d054e2de43aa805d0fb208f437d84211ac62d0c025836f07363f8202ec2a716f21d5402f80a90b8258a4a34845308f6213c00583b10d36183c02e956704b21fbc732469b96be2e9c607874f22e10a9e3aa805f16be2e9c0548beb0222303c1538ab115ea2d0a153c111181e1d5402f8b5f174e02a45f5884d01a25de44b58b431ff62f34b9081839096060a02fc76f00be57645a1883f1776) (ReplayFast.packedGroup 6 0x2eb40688bdb01aa102c5e98373103e158c2b28f17067e048c5ec83cb08563c1c445876b16a10f2e6588584824734c45d680d501a22f6c1b9881f067e081c98d83cb1e2e15942b1881b196229f42058bd30e9643c43d98a391476161444584a9095e27fc68c842116a2179c0f587030eb22f54388870d091a048c0f245859a6203445ed8bad01aa16042c2885b2635102e1b98745085a20ac5198cb10b023a0c319874506e620ac51c89951189031620585a105c228f445c859b09e61eac30f8a7d0c6614e4489800f237e24bc3ce80c510b638c442c97790c2647443398887095643b431483ff05ca1012314c1c92ac204648dc440b8816187c3198a7d1301102e53a840b175913962e284e48827104c3e9880a8bff168417685050a7d17ee3ce893123a116760ed84048a0b0dec7f244e588ea1d74a3d4183a9a6333c1d794e0815302a45d9800f0a3102a60c18b3b108602a45f1884d17aa300430c84e48307060c43e8f7883072ac45b896b316ae2ff40548be3109a2f5460086191b2e292c7398f91173e060c6ef44e5980202a45f181d917fa003c5d984e50d5a39246958c21173d13965fe800f1766278c4f0892d132633b46cb8b7101522f8c7c8961f173e2bcc5ab44cf90a62fea219c5d1256240e2053c0a72dd6005a20ac85906625fa4024440b8c4a26021ccc07727590d8e00b867d1fed05260ef81090291003e14d800e841f1eb452788b92dc9082647185c682e327cc5384169a3f2398c45689c480fb1d5405c400f8026003c4348168801f004c007807d071205c20b4c00f00fa0e2400981690fda07e64d786a082d301f41c4800f002605a40b8d2810fe905a60b4816d90d6004a0b4c013109e003c03e939104da0e2442680d10ac205a4314887b11060fbc350835f06ba2924521825b137625342be81050c02108423c937880fb15cc009800f00fa0484a7b859b109a03440b48157109e002c850820882af1fb43f7801726c24e2a090d70323b204844d787ed113504861c194f719fa44b4072972c816311f49d385ba80fb003c00981690c5201f420a8dc5016101f652688bb0ae6004c007826d109a03440b4862910b222dc03e875502421224bec85e51d3a0672090c01300fa1b940b48629149a22ec136884d01a21584521894d0c021a8c2828a49137615f420584e51cfa1fec0b8407d82d218a42b9826d149a22ec3518531001e004c03e819d11061d6c74e8d5f0bc901f60b48629149a22ec13686a703b242ea007c01302d218a4107826d00fa003c441812102ae292452688bb0d4e22dc0ce86ef2175055e090800f0026220c0b48629109e55fa090c121001e20cc03e820f00262134068857302ae38b40fc91a9075e0d349fc92472aa605b20fcc6e5001e004c441820f04da213406881690c52292452689bb117606740b8c171099d055e090800f105e004c42680d10ac205a431480b124ee2922007c013041e01f42b981210bca1224136884d01a205a431481f907060d8c372884b001e02c64278e52801f158431485731492290c4dd8cd9129a236c2bf857d1b6e220430086030162139420584330db205cc007897f122e23fc193832b16562da48f9815686c70e1c1c183670026083c03e857304da2134068856102d218a442c85fb109e002cbab8d4719c2575442f960d116907e6009820f00fa15cc09085e510721db43b988fc80fb004c1b1820f0242178c0fc8b97173e04641368013109a03442b081690c5215cc42c91a91c8e292452189bb19b255a44a6857d1fe25c9c824860109ca067c07f807d11d507e609085e3041e09b4009884d01a205a4314857303f216741cc85ff243655ba1ccc629195a388a0fcc20f04da004c42680d10ac205a431486e51d6626dc4dd894d1492180c427800b10ba0e640fc89148bff0e2400d88831fe5133e2b08629235229245218a4d1376253445d857d0c020eecb708e23081610cc4bf83dd0f3a133a090c1210b3b0d8c0094415909e0fbe42585ec82e30ebc13681690c52067471183c51c1217fc6f780c91bb21a745b2412182422164009820f04da2134068856102d218a42b991a91492290c52689bb19b2253445d8603033a388c0b883ef122a02ec2ce8415070628b4ab48e47019238240e493db165d1676372826d00262134068816922820c9c2ff8d07239642f4b70800e87df05c437281210026083c42680d12352293445d816904da18a40ce8e23149233644dd83ef082a45042ce85ffabea2cca2ced0a31a0e2c2c6f9441596d22d943b685fe87df004c42680d102d218a4107826d0ac2048442c91a9148625343008415149a22ec0ce8e230c0629244dd8573070635ac5168f992ad22e5c36c8e470afa5b8405881772baa25f20b8c1690c52083c13681210026213406891a9149a22ec0ce817103f3212c753419d9c125afa0b8c013109a0344107826d0ac205a48d48a43122a0fbc2b086292352290c4a686030176180452688bb149226ec5258e4711b615fc2be83bb2dc205c40ce840b11da0c4c46f88ff07ba16842f0872f099e1f0c1f281f887df004c42680d1041e09b42b081690c52048442c91a9148625343018601149a22ec5248cd913760cc4bed8e2311a2583400583ef0b3a2552468c8d12146341c6f9903313622c2a4aac35f01f2158431491a91c8e29245218a4d1376))) (q (q (ReplayFast.packedGroup 6 0x28520d5c36d104e28f445c8a331a62019c1e18feb01ae1bfc40f83270652482c662842d084605ec2f0840512320c5410c4123835606bc7f840c5818a060c3ea40fda97e035c37a83c0818b1f5407e83b71706296406240fd81a22f6c4148a3319da217406280fd0ae617ea062c0d117b603f42b987eb17b21f540c189c117a62f7c443884f10962e0c5eb83b702462efcbb28955146628e45188a3d19da27fc49288b90f56380467083cb128e10cc94b83ff07c60f9c43d80c50fb62f5436c873b192d10ce5ec87d501a203f44e08bd3024625545198ced1c0215cc5ef884f17063384443884b17ae060c5df87ab079624443098a31124a5d943f586990c5248547f881a30189048e3ea8bd917be213c5c183b7110e060c0688bdb0fd6584c59a8e1b146628f467688b919c2184c09183e3135e0ffc2a6921082472f6406887d501fa2f6c5ef88872c262cd470d8a3319da10cc5cc884f170627045e9812312622dac796854f115e1f6c3f18b5117aa009499b823d271527065ef8ab30fa926f64ec920a8fab1f545ee49b19c3a28ca3eac84317bd196e2aa85c51fed15d63d387a5092d10ce2aa8bdf110e17144a2905f1d362e0a07ec0fd16d6094e4988ec081fb26f45d6825301a22f6c4148bdf1d7e28ec68c8a3319da2eb41298bdf108615d45e98bdd110e03f45cc87eb0d3229f4670843309e60f8c43d87d5115e1a2c5eb8b51166a1eac669865a8aeb03445ed8bdd175a094c5ef888701fa2e643f5869914fa1b943a28827146633b42ba8b8319c210ccb8983e3298d246e1e788ff88920d24380425381a22f6c1b68252917f16f49a248178b42477c3bc46bb878a019c0e991ed1e2e4a5c193894712360862345c5d507021a2a219ca3d2a3221e4279865a81fb23fc5ec84331a4e2f4c5ec87ad117d039e07e80e6886726c447f8bd9175a10cc2238bd501a22f6c40b8b5106ee1c042e880d117b6081c1188b6b1f821aec96a8bdd019228cc1e2927e902f1dc440b48ff975a23fc7308bd291ff1fac5d680e917ba060c0688bdb13622f5439689c119e6184c47f923293831fac5d680e917ba27041db977093831b9405c49b1936225fc5ef49b1975a399c5e98bd92196563a4bfc555110e357a485c0fd15191fae5ef89bd110e12ac4d88bbf12fe1fac33180d117b6210c427884b17ba2e0c0c1893116d632d45a889c1175a3b944148c491462114c05c89252e7210dc48549c192622dac1db818301a22f6c5eb89bd0fd61a6453e85730e8e209c6798a3b0c263464a7a8b3509e61eac05c84370cb6334c5cc49bd97b22b945ef425384a62daa35cc8110d72204a4d8c67f17bd25fe4bf83f117bd25fe2558bde8fd72f7c25587e30fd62b8c5ec497d830623b245fc84517b91d1e0688bdb0ea21cec3a38b9917aa399c5e94179905228ec68c81791aed060e4be80910306094c5d6429599f22a32129c0d117b60ddc1bc8b5104de2cd20c1c573012225f41b380d117b6060c1298bd3045e0d3c0648379166a0a547728ccf0e52482c2108e8884a703445ed897f023225f4048818304c215cc34c836701a22f6c53e8295177e3b943d68bd916122e642168745104a38cca5f8a390c6226543dc84a9117d060e068818317b502460688bdb0122060e1bb8b50812325f40488bd3045e03445ed89b110b25de40c1409186ce03445ed86e5137a1d1439680911732094c5ea49bd81a22f6c4d888592ef220945198ced0f462f5c6709770936303445ed89b117b225fc4be84d52d0526c64be80d117b626c45cc8367115e2f4c50e8745146633b43d18bd723b62f543688379166a03bc8a692a7075e081c6308421150e165a4d8c97d01a22f6c075897f86f22cd2075c5d901d655324bec0d117b60db45b540a78bb21ddc053496b80fe40924aac0d117b625547d08b5092ab03445ed8955105203445ed836d199e2daa4aac0d11bba2f6a4a2c3951e6518e6868863892632f7c0688bdb06da20a451980071e7523ae40382d109da12a210ec945062d048e0688bdb166a386c5198cb10ae6081c10e8123078a2e64936876920210876475859b01a22f6c59a8e1b146633b47008a3913fe265410e83b71d8115d64278bde843b1b9467686990ff6081c0688bdb14fa21741688fdf092e12a427b858717aa261c4d5891f0db2087410d873b001a07bc0f580b70e2225e43e485752406119247fc88717bd23f636e85e691db03444148bda91d703445ed88eb1492343470d8829104a2cd41b3837706da2d445b5940d052a2f545378739173123ae3188ce114262e0a46fcc03109a2f5246dcbd3109a2fe2468cbbb1b522ee215ec3ad2d0a0af245bc1c325ed039e2c785930886039c03c48a5830e162c38043e9810e0fa23e7c9250a2a31d40438a110f9e1ce422e8711122a07d45708e07114a00da45ac7391c7d21c628a885f8f861772419c6d3204520be9eb8aec8fff28cc4b286191f5200c2397c6191c551bbe3688d5d0bee2b8231cc6390d550e5e97f839714291a76a0585928c671dd495145859fbe1d4c118936a8817333ca8a43cb8796188c30f8a7509510f2e53e8bad0c6212a2199c7ff03ca06861fe81a10809048e5d680d501a22f6c65881230afe16042118333103a298a199cbad0c6632c47b18d3101a22f6c1b98a7d12f207bc19983290bc221c2091cd3114fa) (ReplayFast.packedGroup 6 0x1bb40058973071239142fa8b6d130a2e6c54181b904da105444187672d7d261614d8b370ee643244bed0c72d7d17d672285db05361bb42a480ef2faa2a0c6ec92c50be925ce14d800f1ef22eba3b3c29b1782117442680910ace2db4376800b00ba003c0038baf12de27142d480f90ece5acc863476785361bb40058b531f360e246b8400185361d1c5e08be317362db422e800117ce1d9c13687d48ecf117442680910ace1bb4005859f15ae27143b38be480032134048856705361bb400580711106017400080072d191d1e426809105361bb4005874716422d5c5cf8b711676076447a8bfd00e2017430c8c7e91eb1fec94480a917dd1d1e426829b0e8e2da459981d911ea2f2442190d691eb213414d86ed001601c4441805d2f46000463f4747909a0244332874711ea11744b996bf165601c4a44805c92e7213404891f9139227fc4ca845d03b25fc402e80712caa2d6c025849b108a3dec0658e3e91eb1994376800b17462d945978071076207649a6805c8e8f213404886650dda002c421805d076e186428d8ae9165d1c3e7d385c11a5e443c07c8253053601bc376800b17ce2d6cb5f8ba316ea079c47a800710d903de129829b06ce3e9c57880f70efe40f2037c06f109a094c14d80f710861d1a037ca83053606e4376800b04a6212c421805d076e1bcc3ce806f12de58fa346c01304a625f4b5f81d9174623b45ad838315060a6cb8a85ab2caa21344b9884307fe1d1c1f18ce5225a33f411e80f903ce212c43488f90196301434689ff0db21c3a4bec97d0026210c560805c92fb2a0c14d97150b56094c4118955165e18a44b9884300ba2bbc4118629109a024418a91a32602285a4b9c6ed0016258e1db87d492ab0c54376800b104628ac1db86290fab210c02e45ab84a62a0c14d86ed00162f8c5ab8bfd173e14f418a87d512aa2dc4b8a85ab1676278c1ba92ff03b23514515853b07ce498c841808b0302237c3338a5a92ab0a6c5ab8be30dda002c1d88369142a532cb658b3a8fab0a6c1298bfd17c65954376800b12e225bc4b98e732a1e032c2d58b710ecf001c422805c8b5724b447b8b9f16ae0a6c5f1825315065c541c18b3b01ea0dd40ec804b0b55094e038805d001e094c3b38bb30b82561c009476780e201743ea82530ece1bb400585c12b0e33a414d8931870601223eac00f0b360a6c376800b175e2d340618b951c621cf46708a49149a293c47b8993117622e407b8b3106ea012c95a93d715a9094e038805d001e2a0c14d86ed00161f545d78b4d01862e545d88e3119c2292447b8953146e2d9cb8a838304a62cc407c81e68fab1f5457d8ce48fab0e0c038805d05361bb466a893116da3f3442680911106323c6728a490712451c47b910f01f21f52498c29b0dda002c498915919c924c6376800b00e2017400388f505360e248a38421221e03e4498896312aa2d5c59d81e7173d258e5aa8b3903ce2e724aac07100ba1bb414d800b0f4632acb99884b13a924c65f18b5319562f82476d6bf06ea2d6a466d6bf0dda002c00386f30f3a233216bc20105ad23365f88ab116791d1e02e9779001e1d1c5d948cb93c222c635186a70a7a5b9a41bc7ad178637d45ce4809908e1fae05c805c8e870174038874311962fbc39b8b548fab2d1c59581e716c91a5634a805c8e8f2d345db8baf172a3bd459846ed90461aa64278628868700a401583428d1b114c9fa912b179118d63948839106e0e1c2eb8d788c5b002c5c7462980263052262c4cb098a23322b7c7a5095d036e414802b0ff60854106821316c218a451880db122a1b4460140db947a22e45198d310ac21bac2b6856f129218d44728b9307624a5c19e81d903ae036a314c6e5043d0bce1b6917c84a70d8471e9246830712a493240c58702004494a8962812303145e88a7d17be094c5b589c117a6432c5ee818301222f544be8a33147228ec51e8ced13fe346445c8f3319c22974bbc862d0c5203bc07882f3166a4b7407c81d91e22212c394926307c60f941f38bd7092e0d942d086d9047a1f243864629818a432c5e88bdd04a62dac4e08bd317be02445ea897d146633b47998ce12ef2184c3168a5d147a22e451c8995030629f4aca859716a2111c2208747173218a459a838126522612314c1d91e2214ec025926307ce4ad408d45fb83b238543568663091d16e680f89af021a1a342dc443390361bb490543cb81de5162179c0c517a2032407791e11669086619485e6835f1ea43d584a881cf1764073417581f23b62068c17511610246799809110ee03144218bdd01a22f6c04893af030620a451980b516d633b4179935b043102460628091108603445ed8cc3018a2f740d7825d04aa213c5c18ced016a2dac10cc0c517ba3384bbc884b17ae5c4c3ce8e6717b21f6c8818fdf0ea65ce41188f872d2106be0d78bd90fb6210c8c68b00835f03140d7809181223cea0d7c84f1706031406887fb11da06bc4b483cb109608621e5d39f08f21c9a10cc84f170603145e880d112622dac3fd8a7d146628c451e8ced124a22e40d7896907c6086459a92af07022efc1b080f9020a07a46f484530b4a202442186a917b908660628bd10ff64bfc5a893b71f8906be51e88b9147239cc0628bd101a22f6c4988b6b14fa1ef43f687ef135e005c9ad96d716a22cd489b8d151142)) (q (ReplayFast.packedGroup 6 0x24400c909d1ede399c43e805d2fb6335430c820f14d5006600c87551096210c3f540199c8a212c421807101962134048807d01420a6c376800b00ba5f6c66a826d0c32006445886e513c227ac4668007117228545a34071833a04d40a58f7d00e20174050884d012218641c482752f9609620cec1350296220c3ad930b1d0e48f42ae414b8dda002c03e829b00925e8409ac013026a4c2c441819d0b82492c0a5419d910604d49858e9d0eea094c0a5c07d01423de43a3413580e20174007807d05361bb4005882316ce030cbbc8ce1064a29244a98629110604d4598836b0296561c90389a4829701c402e800f053601f45b380c32ef21bb40058ce11492254c4118629026a09d444185cb2496094a09ac6ed001601c402e8007138a030c00781350b9e178c7728f3d298504d6441807100ba003c376800b2b0e3544ab88bb080fb028414d86ed001601f40ce838f026a01c474a805d0296003c061977917662e546708091149233648fc8bab2aaa094a09ac19d071e01f41c190c9071a2aa409a438d833a01f41c190c1071e432498a838d033a0e3c1c190c9093a3bc400d438d801e2be402e438382961274556805d001e3c220a5c19d0536052c2a4419d8026067424e96411086587c9f34267909a02420cec49d155a01740ce80132c7602e20cec013071a01f414d819d0b562c84133419d955a0174050884d0122186403e800f093a0e347848383033a5afc5d18b5b11da07640258e0b17921a342e08ce912e21dfc47b925d11090676556805d014218641c6807d093a0a6c0ce83970d1a2a4c4ba4397972e2d3c77a8b32833b2ab402e838d0b3606721c6c07d072e1db41c683832bce28bc06183f905190e361cb876d00fa0e34b578ca7045e030ca6d828c872f10540488397096b003c4364415893a20221cbc49d0bde0e5c2eb8d371ad61dcc2774397870612745da8bb1051a01c49f5428d85361bb4005805d2ef2003c1db8ce1149e22e413a8eeb1c4e1dccb4a42758536003c376800b19c2293445d80a11662076413686a684cf02845ab8b9f17fa23d459d419d8142186414d826d02da2e8c5978b4b1162277c4aa416d8142186428d97f103b25afa09cc851012104d607785db071e40f414d85490dda12d48a6834f258a1662090c1d7138504464b686170c09006600c8a1b116100666bc80190a7a201c49f94bc80fb2ab408880a105361bb4005805d001e04d403e8bab04da392c6e283b716662f2434789eb11721eb450a8bc3143e2d3a03ec135053604e43b18a8307065c5403e8121275e170467285b310d65f4203ecdc502721d8c14d805d0d2a214403e41399ff6371414d83832bce33a40908894826b139c02e800f02222eac1c18a408223028414d86ed001604440b68091033a0174bbc800f1b8a2edc1db8ce1149a293c45d88b91bea2e54b4c813502725a520cec59b02220a6c1338071033a1d546b589510bc906762cd811104ce01c40b6809101422c5c3768275176e18540ce8383267e278c4dd8def1a5203243b08a471556288213ac2750ec2208cbfb862884eb166c088829b04ce01c4376800b02da02440508b170bca4904b4d86151162278c4f089eb1376259445c8def279a43fc0648275051a10b41cb8b4a84eb0a6c58196e484cf2be4374974300e2006cb4c811102da0244050884501963bc400c86150a7a5c847a98b5482db21344238135853604d403641119b8a0444a02816c822305b4426829b02221d54a89416d893a1bb472580910b360284411816d29ee0e0c6e2933f1482291c06580c9011e101cba7823d04ce5afc5948b2f2e4218a430c87d484cf032c050827516aa2fcc1338b9c84eb35e40508b17053659440ec879b11da2d6c5488ba3009604b447c88f319162654492827504ee3f9c8e6820b061220020b6c09102221d5437280a1162e208caf3816d19fa03e48e689c519b218a44f1884300ba186470488cc8143208c14d80a10c522ab42fa4117908618a2050c11705360284376800b00e201740078baf082a24c4985825904a5105608b8383053601c402e800f175e004c98580a1082a0464000855d8eb6157208bc013107e045c672887d00ba0a6c4be41178536045c7be8be70c664a0443e8b0d00b918ce5f081f38f5a1f5208bc29b178220fc0f980a116a6105408c8a8117c618cc5178b9b147e012c22e80012c762f9c398823d1912045c07c8abd0b4a0d3c4e48207191649e2398c3751c1e24a463a89250e221c4c28a85a50dba1b6c3e388008c670a6c5e08be3107e1bb400581f3082a02845a9811917c21cc43688cdb16da210c02e826d0c6608f44b9883b12fb220c58849738bae29145cd483f85362ebc3b3c00f0fa918ce6448117107d07ce009829b03e6213404885670ac22f045d78ce510fa17d6588805c83e70a6c038805d001e2ebc009884d0122220c2b38ce5178102860098843070e0a6c05085f500ba003c5d78ce90eea5d8a050c5f5053607cc02e800f01422eba2fac3870bea1dd457d88388beb0a6c5e094f717c62f9c009884d0122159c3ea8bc10dda002c007826d175e4c445cd8d9f138a001c3d68b6d2c3e2f8209cc3870272560220acaad05362cdc02e800f175e176c2fa841517c60e2494290ab12f917d614d8b3700ba003c5d796b30c6625f220ac29b166e01740078baf0bb6) (ReplayFast.packedGroup 6 0x2f342b386d9174e515439c882b147228c44ff8925116a17dc03ec60b0f9d01ee2be857f01a62222038c001152a2e3c6038155029e1312037d19d09fe0f2c95393bb079e4b12036c82900bb0db4ac9405980022fa45a08b7718260dac9a3404996c62e446d4862c805f1bac2b7401b905218a200cc00111221872009c0590f31003e4e28d9e801702444268628800312d4000807100fa028414d86ed0016003c00c801316ce2ecc19283b1272253dcbe58b311f4e53345a68b95295225c44968953132600bc4d240138002004c00d93af02ae44ac637889b10f611f423d81150226328c80481651062558a00dc0130032003c038807d01421bb40058b7101520ec400d8b3b03b20dac03694cb1a6a53e200dc00100e23914045801b0efd0066007807117fa2edc009800100e21bb442693af225631bc421847d022a0174178826b260d003e00080710032004c0078049176d003e009801900fa01b40078b6680db000403880498b8202acb189762801f0284007853d00021c1424480190026006c426829b0dda002c598804910fa0174bbc800713c23512024c0190026594c0f98bb080370e1c08685cf18560c2c1d2883a803301f414d86ed0016012400784890e0a000403e80f700e201bc00d870f176d003e3828071001e006402e806d00f64c44857407b80fa0064382806d0dda017466a807101420a6ca12884d012218646478a4f117201ec04595dd2dc9022e000829b1c8a06e42568e3680f70004038807d174603dc037406d8002170403e829b0dda002cb188af11f221c3c0244019800202ac036400f977a210c038884b1e110006038807d05361bb4005800101160c9400c80c31dca003c00d84b517563cf403d8b9504d2430457f407b9766030c04880a10536117439a851b19a23b6cbbc400f8026000400c80c301160a6c0888387001e58c4b2985e510fa0a32007c001053600640618ee50122022c376800b001e2ccc5d5807b06d6052a007c6ed0016022c1d880010032030c0488ee5064a01c40508b17001e2edc53a8bb3166223545d881d906d6235c410890d122e1cac4ac88b913fe278c19e95ff0f6218e2007c0010116006408886ed0016030c0488ee5064a028414d800f0c2a01744dc887d1676492443741118ece028403e80c301221bb40388eb51dca002c192829b17662cc45a683b1142a25c44b789bb144a212c44040198116000403880a10536208c088816d176e2eac58b80190bca5e04314969b026a0ce200cc0a1000205b45d58b17022201c414d8bb72952022c00980190dd22ec43cd95e082db1d9c0b6406d908601b2088c111162905b6a7b806c822317bc000829b1046044408b977882234274000811082970c947e78b32822309d4436408b800201f425a8b66800301f40009311011604445b28013014201f40388b750a7a2da414d8063109a0244482816d0d2201740ec887d22d62caa088c08b00020444988838704c201c403e80a105361bb400588230296006cb5f8ba3179215149fa81d90c522134048902b11ae159c8fc887d0d2227144e488392ca614cc4ff872917e65cc4377414b802600040a596b322d64c4405086ed00162134048887d00ba186400389e1106d052e376800b01160004988838700e20284009884d012204d441c96530e52052c0b88aad25d505c6192856702e22cbc5388b9d06d6235c56d83b12c4e1b443d787b1113a02fc4bc8d41095217844fd84632c0217720b8c5670a7a47e434889412d761b44912414b8002594c42680a105362c5c583884b21b504d6050829b0dda002c426809110fa01741368619000e232a045c001022201c403e8bfd01162dc2088d3112f82015c09a408b8dda002c1928001262201c4050829b1046044402b813515122c845e28b9f1676022c1d8853d06d607644f189e513d618a446f81b112a6264c73980a90032159c56d8bef0c6a2bbc19d87af0dea0a3c3df4135870e01c43b184908223028414d916b2f822c845cf853d00260066376800b109a024443e90b700b9000603880190002176c7228f79003601b4426809110fa017408880a921590446050805d0c320a6c136807d0dda3354005807100360e246708a4f11720444a9c8b69169e4be418a8369080a462c0e480c927b5044605086190dda002c6708a43129a29244f885670a364204301817102aa044419289170db61b742f387b30f6a12ba088c07d16ca1db453340cb8e820442000c06d0196028403e8135165607640388b75168e00645b8873714d22c5c7d386ed001621340488001120a2b6c7c88b6f2b1a052c4b88975125a33644fe88bb1942182c8fb85a320f6118407d87bb090e47c20a5c31501421bb40058963145504d605080cb162e01f47d3801900e21bb400583250762004c4268091000204d42b38f9114ca2d5c5948b5b16aa076446b86d1244a245c6a08adb117625c4231907b06a904d6065807d1f4e006403886ed0016213404880010ace3e440a5813517fa336c5f9414b9676336c59c41358142159c376800b07622c5c03e81d9142a235c6a18adb12e225bc4ba892d12a6336400388bb29f232848fb874320f611842d180fb1116121c8b440cb803201c403e80a10dda002c4118b6916662d3c5e483b10c52285400089711f22254c51b8bc2803301b4038807d01420a6c376800b109a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a270c5ef0cbd00762f7801c89bf17bc26f44dd8bde137226cc5ef09b105ae2f784e082c317bc0b5409182c20242321c6430121191e323809082bf057c04846458c8a024233dc67b012119d633a80908c831904048463f8c7e024231ec63d012118ee31d809089a7134c04846778052231a142c73d05090d0e1a186768007000c447416d82da0d52374c02b11d51b760108adc8db712244cf46958ac2289a1e0c02d0781143e30f850e8d23362424141ab8bde218a030c061035506c633881b084e7221c13944bd80ea12f226bc4d7176d156e85c855a8d1f4d4c1aa41078b86041a250c41909411a36b9b83548d0f4ebc9d841038ba2040a342c76b2e3514163a8850486f70dec6be432180520c8233cc75129dd192e1c08678800b0014400463987022c2231ac02d1111085e01582168c6750c431444738eba11ca306c765155511b6015846c896f16fc25b41bb8fba06ea245c48b0c1918763ab8d0a89771d5c25d46178eee5baa308c7db2319181632b9118858f0b1c55a45f58912415a111c2230c5117ae4b3838e8bd35b141aa45e5a9aa18a22f1d30d0711176e91f83548baf2b3c31445d398360a3a2e7c41920d506de0db93568b333cd41d2414980a6177c0a4825500a61662031c36d00c50a7e0298765053d172e96785d30a9d16ae308809080c7018ca6a45998eca338c14f86872ae5018e0318b651e6e0d9c2cc8b710eca2c4c76e45998e0a16aa031c59916d2173c031459986f22cac79b8a6f0b322d9479b823d06ce0de4595810d19c6556439c85cb08a607ec51c89ff29022dec4258b728b973cdc128810d0b764ecca6a45999e6e0de42a78b2a80c73cdc2cd80630b96175c5b88599146228748788b6f16ea1f7c9db45998b363cdc1b389250b324a3c2d145998b3224122ebc59b03f628c44928d9f2b5e24122e7cf3704aa16aa2e5c36d06f22cac1b3939329a916ae2d5884329a917061f6835e8b57008c42594d4853f09544cb829f23863b72129ca3319da43ea011c37916563cdc12980230b23409403f82510a9d094e2cc856f06f22cacaac8f3729aa02441298b73109e02d44e28a330b2229bc0fd8b648b23394c521894d16c62db404886d914d22da4482806323ee57e4301846106561ea43d58740804716644828b69012255645b986d906f22cac79b826100462dec6d287cb0f92213c5b180a716ca1ce40fd845d231228e4518832b13fe24943888d9f0ce22b82011cb690ade556479b809116f6213c66a85ab13f627fc6768a3923524fa40fd80230b222d9a2d5c37916562dec5b988b516ca4fa4053c7772dd6221c0534599909a53522c8ce6116c915be5bc836d06a915762dd851d0c9612022a7c10d070a0d82061d5670185000600088d08a930004545451b800225ea277c00115b106a600081a889cf000446444b580025c7a258c001154512b60009522893b0004258449180024f8a20ac00128e11006000943487f300044b443cb80024bca1c9c00107250e960008b5c872f00045f4438f80022a521c6c001112d0e260008c06870f000460643838002224a1aac00118250ce6000889885e300045d242df800217aa152c00117950a6e00085e8851f00045dc428d80022dda144c00116810a0e000878284fb00045ff427580021dea136c00117e909ae000877c84d300043c0425980023062129cb790c322db20b6d45502d909161e4820f83ae391a0abc46102ae542a0f9c08f03e50666911819883e72a3484d8594837302d466141b597c6300430c9528833b4b8c70a951516863a0459641918002304c5c88bf71f062d7a0b8c00116ba2d041ba8170816b33b4426809119aa323c5c280b516d9052e000884d18262e3c573814b157633820b8c00117d2304c5c79347168105b65f58bcd174e47dc4a08a3b143a2fda0b2c745243101be03793bc82af17dc3e641558eee5ba20a5c001109a02445e5856712f6304c5738600827b0004a0041359d4e5bcc9718a3913fe1c340118c008223213407b8829146633b442e82df0b2103de00090e881bf00044128c128187037c06340a1910e1b2a028c379168900960008c1304c21fec5a18379179a2a6442680910ace00945f595a12fba20a470a8a31147628f430d86170c2a249468c88bb1172182c2d18ecf23ee1aac07d8453011630046cf8461030615043cb89a9135626cc2d085e111c2230c36e8245054a2364028832701b9022e3ed952c804b0004426809118261fec5a183790d32221caae884b1802302404587770aaa030c05095bf0fc20092061c8872aba300404a83f308ee1ef43bb80c30002221c04a80a71686304c1bc85550eee213c5c88685109a1b3436585c50ba2184c3c480f7179a2eec961811116f2534c8db8195044204f2088c325076226fa07bc3f3109a0d7c1b281c70506062cae3865e8187000460981b52e1e0d7c13e828305121bf45398bf68157212c6048ba70e7220ac5198a391462347c65889ff01560fcc79691ef0f7a08f4a0b40ab974e1ce44258c090db2213c5c88699109a02443fd80a907e226bc3f0854d01420d8c3b585bd17ee2eec200842d0ac2081c2c095452a7e2de2054cf2d0a9e1f8c00b40a780a61ddc1c2884d0aaa177c25581490d9a1b14260819109fe029c32f40a181423cb48f189ae81432d0c1bc884b181221340488ad10117) (ReplayFast.packedGroup 6 0x24944bf91f717d503ce160814d0fde005c07987571f1a10ec22286fd04520f1a079c2c1037605343f780172dae219c439935b0b12212c4218467109e099c1a386cd06ba0d94b8780f9104a28cc51c8ced1916044417b85ed0c2618640cd86cb259603cc14d97ad158a165a0cdca31124a2d4c5cd859f0be1044616382c1037605343f780172dae212c421846726b61624366835d06ce0d1c4128a3b1a32298451e88b91462249451c8c8b1ce60d9407c819b0f7a1b94133820705a207ac380821b1d4a246448f8111134230245e68c0f16be2d0c3cf8567242a473418a91370bfe461427b42c78582212c42181bb08ce4d6c2c48347029a1fbc00b96d7104a28e46458719040e1c0475282c702230b4416081bb2dae212c42184670d9a0d741b3935b068e209451d8d1914c228cc67683650dca213c13385ed0c46189442d84f70222247c38b821b03d2010a38cc3470e5d1b36b6b935b047a1c6420dc6fd040e102e1a3840b105a0ea451c8c8b0d990d1eb918b5b0ea22e8a0a6c2c103764d6c2c4884b1086119c42783471bd241e4393871f002e08f439487572dae20945198a391476322c68c841b06be0d9c530814d058f303c5af8ba716860c54282414d92c233b437282c104ce17b4311862510b61b3410382d10e0213dc752891f0222086c1638f8b011e07c40f780c712f205342b383ab1701106e00b96d70e5208f442183590086106c38082070e5f0ea4366c6cd16b62e8c99b8b3e8d9b1e745ac916916790d1e1a380171d220974982875706ca0e0491b4347a6b6162423382672dae1b34a2f969f0e021ca438d8207104a0d745198a39068e33b464582f70bda184c30f85971e491b363ab8f8d225211bc22286fd04b60f1e11883c68b131f6cb9c87531d221becb1c945f093e5a42233c355027a03dc3ed86112e721d4c748825b0df658e420c839b08fe005c77183c780f2488c9e3439b8a3a119a0ddc843109626bc1f8886b10ea0fcc0dd8355027a03dc977839a837726bc281887707e621d443583f107c6213c421884b0582099c0dd86e527824bbc1cd83c728320b1616285890f3a3af45ac8ba1276a341487845898ace5c8c6048a9917222d7c5d387a10f3e0ddc18a882d147228c451e8c8b124a22e49da91850806228c27b8911123e162479c85a50ce2114c0ed8727047a14122c4c911174e2d7c0cf95610bba5fb42828545847e086a162d72315061a64332854518122a645af8ba706ee345416289e7168603e430a838117765a5cb6145458e5e56c21e3d3c1109e210c13383c70d32303c6028a91179215145ad8ba30e6a27421cdd7390ea60e6a1e3c6e504ce1b343a18747078e2e8c2c48b9a878f0edc1bb85030ea2209443c8e81147a464c30988b903921d6c31183c70e6e161a3adca9113162a023a3cb8d0b122e123a1d3c116b616245a94737876e0ddc4148879232628cc51e853912c2259445c8913034221840ed46cd981e2fac2c4c54d08cd06ee13393e701722fdc0dd920118122a645c88bcd0f4e1e945d38b5f2096446c5198cb10de62fac139854d102a56a416d82d90192506c37686cb0d9a16245dd46f38cca1a3e3698567143a1d145198a312312032e4b2892519ee0cb484090d3098a032a058c9af0fda4ebc05842c58a7a19948e689c919b239cc4f186ab03a20b122f8cb37239a2cca2cfca3b1a3228e464581e724f22f9a233d3c10ea658e450c4465946633b42f6861f1e490ea63478b42874f2f341aa8c4917750b0642587470347008c3ed82c103461d4cb2797388583008c1608b6d0e862dd44bf82c116da1d0c5ba888700461f6c0d187532e721a44796847d135d068e42581a281ff141c2b38467131a23c407f90330c050aae41482ab14650b163d0879f03ae2104254885e85830a3434c80630e6e28cc4218b790557213c05a41cb88ca26244c685f92c0215da0dcc53d12be17c435640239096008c0d1cb6f108639ba0d0c3e702a60ea41d383fd07fe0b14155881f065a072c0d184c50c11008e5b8828d14d2099c37286f30ff6212c5b9884f03721a644218b79004633543ad8b671cc22d9439c882719e628e45188a3d0c4618944ca89ff124a22e43d588550952260c4a389ab05822cac17f85431e3a0b8c02581a1004d0b8e36c82e327a50bfe36c87c9124d0b064a389110d3204642cf929703b602040d0c317034108b63b5831d2d9e2044160822d2ddd0b0617f82c08b3f0a3439c86d904ce4f54b098b690ace117466687c90b3e19c42ee475b96f233541468b6304ce187c8d48e8114921cec39c8d0d168e2d9470d80a7165506e6421828d00c606e45bc47559c3246a236dc5670db5048629e9137100e0c343ad845b0eaa19a42e388c10ec204840ec84f12a551d8635690830c360c4a3adc53d100e0c34a679137093612542788ef312be1ab433486670c36009a3aac53d0d563eec090474790864fa23a1c7fb0de7210c5bc884b0de51cde414828c8e6b159c3d487fe8d3715848aa91a886170434615869b06151cc619287f08e571d7490e44ed89da201a387c74521e90c069578301203d002638885f715c2002441e4003864e000a122c62f0489104e3a9841285272074149470dac2627da376c5612c7901863a58060836307340d8469784de03aa2f7c5ef0d2d19762f7865c8d2717bc42b465f8bde)) (q (ReplayFast.packedGroup 6 0xe3c05d828f0c52099c1a4851b10860d5442787ab0c3218b40a5832d06560edc10784c48693282c17bc28d064a0b320cdc619128902ee31480bb0ae605341368397058a0bdc0cd828c85ef207c40e960d059b213c31642c590860d520cdc381201902ee40f814d04da0e5c152851b058a066c146862904ce185405d89bb19b215fc2be85a30192108407c92fd0702032c30740bb84ce185408c881f07120e3c4b889d313c6180c300851301761e2c3c984cb0992213c316807106560e7c06582cd059e139c2fc827d11ba2574121837c83370d54192819a858b146c1528397058a0b1e354862c858b2074192902c840711241a48d6483a322cc1f5825d07260d720ddc0d506d63fac712920f092e1bd434f8580813b158430a809d1c11069e3159774833b075c0e8811a83372124316414d8c521b94421813c80e318b41958070826b25940a684cb0c01044605c8f4301723d1405c8ea704ce044409a8519108630244278beb03362eec30a826701722fac332884f172230243d387a51532159c4128e33146610a40a6419b84ce15acbea80ef05ba081c961816d27da17640d3414d92ca25e487f832b0e81044605c8111026b1cb428c4111817220945198d1f11f604444218b4282233d1c4128a3b117628c44928a3913fe28cc3fd8267239a47dc07d82030f4a1e9c28c86652a22125c2b391f908c6118451287850f9617840fa8d84804f009c8ca40f38c3e3a0206ec0d30305009e4258843027a032c05c8c0117ee1cb401387bd0fc61f8443a80172716045411e835f1b0a0d9cb7b40278196210c42580b9180204f4160802727164abc5a1837901ba221c79689af07e215341b1880f0b8a02ac13440dd8582032c421884b0172213c09e802701e64abc5a18379271630245fb87a50f4e2a643fd826717d6568470d8a3b147a346445d88b90222005c09a86150c362eec29c84f7224a23944a58ba701ba012c5af929719820ebc07c94e7236d04d6013938b0ff6210c42580b9027a2fdc60487a517d64abcad08b431c3628ec68c88bb0222005c51e88b9147227fc51989611462213c079837918021cb45c88ea704ce27e43568531026a4c5c0938bbb01f244941b28cc110d609a440741358cd2140c3d287a70b36032409a8ba715aa123c5af8d5d0e161bbc8db878d19ee07d41d785fd075504d62818a99091244940c180d3177504469578b4306f2099c17083f1196a0d945af80f903ce049c5d380c902221fcc095c6ad025e142433487d88223184c30a8bbb0b7e164a079d2af16860de46008bf70e5a099c331867f23b221dc5f595a1196a0d9406f819d01f216b451d86130c2a34645dd9047024d009e11e884b108602e46048bf70f4a1e9c09e8c010e5a2a6442787fb04ce009c331867f23b221a45f582e104a259ac18080df033a412c09a8269168628ec30d87c9091222ec3c24027908608f4600884b18122fdc13380f30222407c7968b4317d6568470d837914764f2c7648d1911761f243e584530b6616ec2df80f9177604ac093851301a6009a088c9af06b611c42dd40f3847a210c6008bf701e60fc443583f306b64c842ae880f102a0a1c13440f390862e9c4258c0904ce407c7968b4317d6568470d83791d9228ec9e5845308b6346445d87cb0b76123c2fd80f90d56186c0958669004d032e160884b1086213c06593af01624d6c343901f10ce03cc09e93e701722fdc2ed904b104e3cb47b98b5f174e2d0cad08a391476012c4ca8d19025603e41b285bb047a114c1d486f5093103ce058935b20da03cc79686110ea6044412e96391f665a42079d06d0162407c9d780f3029a4e341b2938b0e4e0fe485482290b5e005c158934306a24d049a29540829b02c480f935b275e08f412e8017022a16ec38d86fd040e102c07b83a881e702c49d7847d0e4e16ec1ac80e5007e0fe2065c84f1086212c160826703764d6c23380f3012e026428187ed01961b949778111068e05346f487270e3e4cc42b3819b18122a645c88c0f0f421e7c163838106be041417b82310df214949a5807902de0b1425483e507ce177217bd47d0e025f54064842121c90b1e4218ba716be08f45a188251472322c163419b90864cc411e8347109e099c4128a33147228c46768c8b124a066c6028a9116b62e8c3d587a905ee2cfc30585050bda18943b742f7952204641c088ad06be2edc07c868b239a2f9a0cdc347104a28c44928a39191628cc676884f0f3a2d645d082c703362cf2163d3370a0a081c4028701084219e20cdc26707020d7c07c91cd17ca1a2c47785ec829b025c04c87ed25de04440a6932704ce159c229935b068e209451889250b4a03e41b2835f047a1c6c1c0841a829b4d6c1a38bcd181e2e9c41282670ace4d6c5af8453147228c449285a501f20d941af871b070227a45a141118fda0e6cb9c40cb8fda026413393e701722fdcb6f85db2096456c0a68c0915322e445e687a70f4a209c5d38beb0ace28cc51890230cca032a079c2c11096210c0dd846726b6213c13380f327ce02e45fb96df0bb6412c3ed8c0917222f345af87a70f4a04445d3902310560cb41958a33147225944ca819b002e0974982907906ca0e04918419b84ce159c54c80952dae2d0c0258dd70bc2125c0a68beb0cca42020a6c88708ed04465e687db04ce2b0c22988271462) (ReplayFast.packedGroup 6 0x4f40c78359037b1f6c314415f812e3a9438e815f07da4ba41d6415f8d2619ec2d5815f1c0a06f41b243c78b9e385a1acc753068a025404b9201063e204440985550d8611441ac43458fbe480474880170a9a4f7c409418f822e3f7c09e4189822e04f47ef8117027a002c02c87531c2e0624684839b022a1a0422885bb068a12820c4ce1705ba1d4c1a780971d4a063cac2843f08320d6403c8c270e461f6c0c48fb5079e1a4c33d85aa831f0b7470b834f012e0bec3a983c70aaa3b8c4bb8079031e4f1c1148de71a92495425084a5072622dc0a143c7812e5e0c2258043068b51241f084ad068a0d7a1a7c7530fbe4804b9c8e91011a517c23c932c85f71d4c730910314a63f7c16e897700f20754bc18f9514f64f1c12a831f002e1f7c2a68812857f005c3ef9078850b0d3c56486cb1eca17ba11ac3d5068a0a143af8a35046e08d2142d5bd26d509162de83a30b1e114400b87df0736275c12e907926fa059c86e830107b104fe36586c526ae04fc62c41c7813215343ee8815101e0b6c3af831e8017002c314418b87020f42005c0590016153404c8267110e210c25587e1027a11dc40a880f086e1d4c3b582fb00ee0e5c16c870d1846120c26f852e801701640c586b30d62002c9588629141212aa005c0590316002c09ac67f0c51002e0c58059001618a442184ab0fb65c1409e400b80b2062c3598613001609f41528629001f0e2436c828f0abe198c02c838f1086213c255813d06aa18b43f187ab0f5210dc09a800f05e1062e02c8285038e0a2c08b862904ce213c4d783490fb61f8c00b8397057e062c27f84f929e63b8c380876b090a0d5c20f836506ba010c08490a90725062e14281c70516045c02c8629109e099c1cb92c3071226bc1a487db04fa1b643f180170c5a0d5414782a50abe184c1c7807909ba05bc0c5819513024c0c14486b5051a3a149e38407075226dc6fb824508421da4a2643a999d61e521cbc07700e613820e3c1c70517045c09e41c7822e01640e38017066a18a20e3c059050a0e5c17b8095022a0ea40e384e109fe18a44d787010df647bc1458356838f07740c581c707e618a21d4c115050a01641d481dd0316071c058862887531d4c1cb82f729e613821cbc07700e61384005428580b218ec32786510c9a4ac409e8e61050a1b8c2de916108a20e5c1cdc75313ad0e5e2408d7318461654118928c866b26bc19a42859cc20bc41aa8389054a0d6c142868b051a18a4443884f135e18b41ed8349000e08b43ed89fb074a09f439e8e3e850b0a941788355051218a43fd8699109e26bc31683490fb61a1413e83a50db211740258285081a1cf40038a01051a0ab41188fff09310d6e3de8629135e0d221acce1728be5ce21a4c88710f50bde31e864100f10b3625f852b22750b169048016858712cc293850084e310fc2804245a4a60a3a0b9c15f0b5505c620e908c81830b744bb80c0829b3a942d5414b897a004202cc059034901c60a98aec80b30e24161827d0db218a41338071072e210c1aa861900b20a942b389151486338416640598c52053406e884306aa0e243d487ab00e20b0c02c40c3a33a11042e1919d249e13fc32e92c7031608a4061405984ce0e5c136884306aa18643fd838f109e18b46708a49149a293c4a988bb1172052c130876b115e294c6a4828d02264e848ec86e3051201640ec836b0d760f9463f8aeb0d59052e1cb83550c3218b46708a4911ee0edc13e83a502960a341b48d4b040e445461182f102d20a2402c839323a6079a0b4ce3729e21b8a0a5c3a5072e0d5430c862d19c2293c45c8a49132623dc2cd8a0b02e60a240b882f100960f9c39e92b515a9037631482c5072e18a4133828f0c2a15841c482c304fa1b64038814d071e21643d480dd054a146c8719627029609140b4827110a903760a680710c520b0c17b828d0ff609b41ac828d07121ea43d583970c52099c14786150ac20b0c0a6826d071e213c3168ce1149229344dd88bb06b60d241be828903b238242bf86ad0cce03721bec9ef0c950d6e1468ccf04d90d661cb876b0ed20bc41a4c28f074a166c13386150ac2213c3168ce11492293452789bb11ee22ec45c857d0a26108497e864b05122b546a285091c110bde133828f071209f436c83c50d350b0e0a6826d0c520bdc0d287531fbe18443ed86fb2e720d2428e82c28693288c409827b1f6906960d2862885ef18a419880ca8587127c7d9420f84aa1fda100c76b1a9103de7ef87532d9e08046c7807902ba0eb205dc8ff002102761ba88af074901c6314826701760e5c03886690cce02741628267103e0e5c1c488590c32213c0b8862d065a0cac67083e5073e139c52184cb129a181a04ec14d04da213c3168843064a0d5414688af01ed01c617b820f00e202ec0a6826d07120cc4065827d013a22bc0d2c0f70589027613383a5013a05ce2df8447219a4bf453b8803058601dc32e409d84ce0a2440f8397071e0bc404e86190589027639e804b06ea076435389e313c227ac47b89fd12ca22e409681e727aa180c300926302e60692038c267072e02ec14481d9103e0534136828f013a185470480c901aa27844f5828d12ca22e4aca90ff0c020e941ba9263109e01c2107c0bb072e0a2428d88430297099c0ec83550c32391c1db82cc8177053413683970712))) (q (q (ReplayFast.packedGroup 6 0x22ec0c384210b1a0d44103823504ea339c1014275846a565c9f696ba830f050409d864f022e200c32c952f04c620b43228613030e165416f859b0407212451e88b9147634641318bed16c22ea45a28b9313f219a43338ad4830f03240a0813b0c9e045c40186592a5e098c0c38bed1752302c13a8b44830f04ec32781a882c319945e7413b908a210c08b81410ad621248658203027606a45f68b451752302c0ec81612be22d843a88e03147228ec4ca8d1903ce0dec07c80c9030e3a142cb82070df21084220933725ba3f8483e8297047a123c1b2942d0cbd05865d4856b168a2fb40b08bf90da609d4064859706a21084a254275905a28ec68c8bf903b20dec093812d16c203e4a69821f1982081c601823d27da123476441618e52098cb69837f1d8a05845cf423597ca4fb45f0422189f6156a101d0cb109215ac08b814102760b7c2c980c917da2d1454e8ba918162f3c5c981d904062fe4af88b611c06346c1bd42038cca1e9c3d2868e827715ac42481170282276c101882d147228ec6458d19168a2ea460893752be22d8402592791c1e081c11e818718461c0445294e90276032422481c926763b2c8fa42038e5212d46678346838f03bc11a4141908605020d9c35f196a045400b929b052a023c2c585af07ed058639495bd0be901d603a8aa10b2e10f40898ee9018e51d40b04141822e01441018657038e0d9cbea80ef0ad609d41108597087a041406381b3028209fc2a54275822e210c128c37716c108d622189b4838f326c08b81c706f20a120e3c20300ea01dc1b381172a2a040c02b8235038e471c12888a52689094602b827505420a74128921e850b045c0e38b3f2a2a08bc59c879b108a178a11ac1c7022e0d9c2b5834b108a178ca8a822f06f25cfa101c11706ce00442b5834d069603c403c822b2a29071e327888d26d2193ca7a8843108a432c446836700ea01dc2a984bd020621942de8203046a0a140e3818e846b22344328843046a063c14887f906063e7a148c80f102a0a4413442a180ae09d41504237849a08da170c6d10f8a249a16cc1d306250b5e33485dc858f59eca0342c588725b72161c4f909bd0ade54b85b284730d5411c8bea855b212c00542818b9201fc140893c854b1734790429ba68a03b40ea42818b9253aa13ec5bf219a467423a8e8f00aa12e427e851f0ab109ce31d8faa84bf0cc41b8859883c7542c00240d1980a03445c541b7909e2e420d2c6af182104f69db967b008904ee04792db21520ac49a24137984e1d64b8041358bce26b2050c613230e18fa04fd3050589002e00581a480b3045c1aa400f845e0dfc828400b80b2002c09e828b001e04d48128629110e027c2e28073135e02a408a81370b7501ce4438097013215343f080a1102a203c0f1876b00e60c7a09bc9af1ae6120419a83650e021bec010828104bd027e443845120be02a42a689ae813b409473085bd22a2114481885b3231e12042a686c680e319d433e807f0d0219fc73085bd22a2163c8188d7302d2529412b8693245a08a415b400f80b204f4145811706aa0e2413e86d9071e0a9404e8663001e0a3c73082f108ba18a41338887109e1a0c25585670c5a26bc17087e3013e0e9439e81370f161f2409d8711047a0d9407c85a9138a259430086090c4a01c209dc2a50276280209bc2f10e7a38e4152409f8ed60c6c408400f8c5215cc04e813d054a016408b835504fa099c443861f001d027602c809d110e18a204ec13d054a0e2402c800b0516045c1aa827d0db20274354862d076e18a41338567026e08b43b588af0df61bf41468421040e0c94aa289b7129e0d0419d80c906d60a24995809f051d04de02c800b027a0a2c08b835507120274354862d0c520a941338567076e09f436c83a5026e0a3419283692a8a20844a789430676081c37e87290ed20bc44f687bd0f1a0d241f19508826f0e9413382a504fa1fec34c8389026e09ec14782f10ad60a24143835b012e153413981b70d950a1e1ba804b0e7a11742b386d9081a38e45008a0313fa19c433782ad126600dc1548f890612090c46e41b780e6078a04ec09d058d04ee4a08f12813b0a9408b838904fa1b643fd8699072a0f6c09d828f1cc222bca7a82f1074a0a2422e873d013a012c31482670ace06dc43d87bd081a37fc5008a030ce219bc15689330ef20aa47c48906836f26bc0db854d014104ee08b839507b604de152855f0ae60e2413e86d9115e0e9413d82f108ba1cf409b85310a9a0d6c206893b1402012c1568941051212542d28381084203e4ad941378d961b1414d8381027604dc923427b915e15546df41bd8cfa057a0c7c54d013222344328843109200441ea942d031e0e6418f826928da0b0c40a418f8a9a02641bf835d06be06f4794946d0502063a0dec37f0a9a0a1c13d82eb031f46d436586c5026e2b220c4c555102a203c16d8777063d04fe04a888d10ca210c2aa8eab03122054181813e831322342aa8eab012a219442182f5027f04fc86585ef0b8a0d94367810d26ad057e44688650b7a0aec2c78193029635cc0818555094659a20a5c2bb032616f444685b71e96052c87e413d822e04f40c783590ea60b6403b8059068a025416b8189001606f404b87531c2e128420c845108fe15544bf815f102506f608b813d037a5ce21acc059022e) (ReplayFast.packedGroup 6 0x432c0a585dd03b60aa446e854524f105d63148759199e1bf47d68b7a82cf1c145e7801b201618a45de90f1147a22e451889251472322c3a58b930d321ef428a87c3276e00841288b61062a059c1f181230ae2171c48980650492012c5a28175030f2dec03083b10b3905d61c080c50d420d7c3298547020a13441384167862a18a48788a3d117228c4492874b153a4ed420190cb2fbe228c438814b8ce2067c87641418eb24edc0228305041d0086010825b1bd24bd4229942d02ea00ca09ec4230996115448440fd868e4f04b7f406d81fa18da00dc8450016210c00d401dae8a2e2200dc01b027a39844248141003604f40a5801d00da2ea45c9941f18061dac7d181fa82bf47e45e74153864e08620a5c01d00da018c00d813d1fbe081c0a0884918be2e4a0a0c01d16f504f603681a88263054cb0d412d88be131c48440e987ca438206dc3250dd61d0449c82ef095d02ee09087c70a7a1ebc170819d0d5a1aac30d84a905ad006e421801a8133075c30d8ce680370074036884916f618a42f2810f17262fe40d48bed003628cc6988daf01b6432a03acbe10e8a2e6a036c8430c9e01b44468075057616f422880e9017602648c7839b037a1b22074c64f09ca2abc0af409980ea01b404c80bb8b7a193c2c78849111a30ac2668419090209144ed40998c9e01d42de858f00da22340b384190296276a03ac06d1092193c00e80750baa026405d89db075e0f640cb8c6b0d3a1a1408b80c90e523cdc5bd810f21f1026686585d5111a193c07485550d9e077c2f789db013214b40c440bb8c5201b403a8c6b13b60ebc0648849003a2dec2f28ba917f2043c3a290f880eb01b44248845003a02ec03a89db05f6432c08b805d16f62f3c5c98c0b180620a42b386d9282902ee446864f0ba2050203ac629003a2124422805d21962f3c5d48bf9021e302c3a2883280db193c03682bb0b7a11442c780751856133420c801701c6095c09882fd01760a6c113820480eb01b415d80c90c9e16f42c78451003a463c05d8fc120620884363884500fe19f4424812d09025294005805d027a01d45bd413d8e5235241a3412d84ba04f41c9836106ba16c416340edad0216ca05dc06d057621240648629003a02ea05fc385053d01b6314806d0ba2414c7e0801d1092032405dcb7b0bca2fe40878b9301764dd2036c629197a193c424806d0baa5eac635869d0b1e038c07686f908920f2c9a28205056204c41fa81df1d9501b6424801d00da28cc51c8a31147a34c44ca89251172432c5bd8a9d0bca30445e78ba9168a043c5c9874b0ace182c1d88daf025a25e405f90f903e2103c2fc85dd061a0f94a9d4075821e01d20a0c55522621b3c0c685928177088cac14075ab062e4a00ec843108a050408b801d0022195c05d8075038e4ef40c38829146224941c084e307a6432c0d983e317da3ddc5e741b3947a22e454e8bf917262ea45e78c0b17da0b3c3794187993601d6421807482771524306825880eb432c09d801d002201d432b80bb07a60ebc08b8141105228cc518816b12ca21143028bf917262f3c60581a917da1b4c2b38a5502c22454261839f0c1101d600e8187219621140a0813b022e004432b8829147634645308a3d117222ec519896512c2166c1e983af02d60f8c5a28b931752302c5f681d9034206fc56a8b6106fe06cc03a41bf8a66199c355418782760074008865707a60ebc08b814105be0a548658829146224940f4816b168a2e4c5d48bcf17da0f9433291f7239a434c22c800482d728f445c8b45270a0ffa09dc01d07ae0f540818699003a004432b80bb07a60ebc08b81410276211444690cb0aa612f42de8829146628c451d8a3d140a346445c8a6102d61fec5a28bf917262ea45e78c0b07ce0f942b386d30f9e33dc0c387452311061e196839d18d2132c264892a82d70ff41ff83070392206440a86cb0a5a17bc9f081c50386372a09dc01d0022195c05d8cbc826b0ff41ff81cd05b104b64168a31124a2ea45e7812b88b219bc789401d908a210c2b5813b003a417409586450cb204b42df859508720d441128113192616d40638471037e197a096c12b0cb21914309813b003a417409a816b022d04ae09d801d20ba04d408b859706a2108410391b718162fe42eb93ec803b04ec2448117028203c400e860500f2061c09a812d0c2619142c6952f00aa080c3fd83a32de628ec51e88bb117221245f68b4517262d840ec8e152a3a14ec09542038b7e080c1359092840716fc23a827d0eca0ada096c13b030e04d4078801d0c0a01e4064811702824334210952f04060e8c97196f3147228ec4ff8d1917da302c5fc8b4516c2300c9f681d9024e04b407c82651926114ca404203871a21920c3c0f10276007430280790b7e193c485822508a22abc00b82570562081200ec13b022e061c09a801d0c26191432c816baa5e2fb45fc8b4516c205843f94135847639841c6401d830e212409d8117028206a486588290ff612245188a3b124a346445d8a61003a2fb45fc8b45179e2e4c601816103b2159c8e691f719ee3284355907b01f6118409a8540803b2494078875d22b63b1402a816b058a023c00e8de7158e114c7898bce82d705ac27a84dc830f04ec7e089db26e904ee42288430ad604ec32c88030c8a193c3098117028254bc131882d1476)) (q (ReplayFast.packedGroup 6 0x2e4c0628b7b0762043c2f2801b177a223486585611fbe1d4c70b8207084236bc89e89571a62035465f8a33168a15f441592750c262d84432875105ba359c5d440c580362ef40078011219615844248b9318162a7406288af01ae300c1288b610e521da436c882b2fca2ea45198a39146228ec1968cb1191626544ff892500f62f3c0c38b4501420c3c16892b6814315840258695027a19e42be91dd09d6028209ec42b084602861d4849680f70bfc36c856108ba04f4a4d94810ce2121a008cbf90142300c3968c0b0da6006c5de800f0ff61a64424819f2196158403d961504a20de41bb8b45091618e45e78ba9002211744c889c513f622a41518d410bee328408bc1ad102d01ee00d8bbd001e302c5fc80a1180621240cf90cb0ac22e4c39686d3153a22345198a39146228ec68f8cb112ca25e44ff8cf7065a00442aa811716c21e9c9ea817f179e17140a084511fee2d141b1867d00f6184c09f417f8f4e1cb43d285610da6063c37b85810afa05fc3698211098a1184484418f885218d42f387410c4220d487f4117801e155444687771a4a348c40782f90caa063c3fc40119962006c5de800f219615845fc8c030e5a2234ad58e1d0afa0dfc3098865022e00420cfcb930e5a1b4c54e85e5021e2decb0a8a331a6225e4b39819d8f4a1e9c7f6869f092d066619486352a621bda050cc0b17f21b4c00d8bbd153a003c3fd8699043e175c1288b61105628cc51c8cb11a6226543d2884917261e9c51b8b7b219615840508ba92b5638742be83810c422d142549204814322342aa875d10320e649b580112b52219406480a08313084c2b086d310560ba451983270652347c65887a70dee047c31a41878b92050206bc8af01ad05de1bb910a82df2f1459d861712d5050680f83810615047e2b0862126f5045e134839881af58e49b540c5915e1612010cbb50da62ec2007c117108a003c65e802102b6047c424801b018a2ef479b8c111816300c5b08b93034a043c5bd92d525a61ccc18a83b121f228cc51c85630aca035c6988e7309da0d0a062c11f0042003c2e28cbd09121a6400d815b18220314a8a8055153a2ef46058c0316c2069436c87332fc20c5451c8c9f1ce6114c3d09137031a14c4283856109725ca405b40c5818a192c22292fc823f21240108cbd001e006c08f884502de05046088bbd1816300c5c9810f16f60ec49688abf0ac22d140bac675204905be02e810d204a31c42e5415b8b8a1d5c0c44123a59e0fac4b54021801e32f4010884500161794128811f8ee25c62010c84500162114010408d862a00cc0bb814b009f44dc27680b7059e14fc1f287d880671f1c4148a31124a32843998a3d117228e46458a3319620c540bb814b0b42243c02783b3080a0b440ed827922d2047c3848032809f05d424b402190922e4c00d8bbd179e20a45188925147227fc8058c11153a003c2448699181600840d28c030db21ccc62092d1192e542c3d0832b065a048c2fc830d062a46ca010cc0b1092006c5de8bcf105228e47398a331962304454e8cbd001e122434c8757009e340cb1c8b610caa59dc3a6816f07ae00843de91370f42061c0cb40218eae3a4438f8021011a11bc0ee815b0331013e3828c0b172620a451e88b91472322c5198d3118222a74244810f16f64b842b483b10dc2365419e919f01d2033c05f85e10bf22d8445e89230e9a0c540278248832f46043a74123905228f445c8a31124a28e47398a33196213b440380b70a7e45fc4d4812305da16820c6c6750b65059e28380b680ff059c0c687e900fd06360b383bf1a21059e23a907902cd062623a947a830f141c2848c4882ef0ed4202817702f6256a0a5c1230296100a05bc4ed016d05d627884f31bed059e03f8c38826b1ebc3d8889f0376207c6ce41279a3e32c44bc953118e5034ea51845d0ff9003e422800e816f1d3c40340818ac23f6a007cc0b1092006c9ba8c110c522a745c98bbd175243c43a58a39146228ec51e89ff1a3222e40b381870f421e7c0408c030db20bfc64f941708a6115c11e800f07c60f9c1f285dd095201845bd901f06ca0d745a280f906ce034c0e98126801f18a45de8a9d001e09445b08315016e46143ca8496801f2a743148f4b168a003c1bc813507622dea040c01b10924dd46088167030e2ea43148bbd21e228e4739874b0f3e1e8451e88b9191628cc6588b93153a1c140a0825115062d8418a91370a6a02041f383e50b8e177403288a309520924202817702f6460a040c62921e228e473991370a6a0c543cf87a1147a22e46458d0d153a1b9434c8f9b276a100c8c28175114612bc04082a911ba08fc488891d03b6086c93c418782ce2ea4314869910924dd4608801b177a43c451e88b91472322c3a58b930d5e56e43e087c3028209445418b61062a05d41f183e70ae2171c48980650492012c5a2901f030d05d618a862921e228f445c874b153a3e6c9da840316f6072486597df114617740e68b450b92043492b4167975218a442493751822006c5de90f11462249451c8c8b1ce628cc698874b17262a74372900b08022f3c38281670f421e7c0ba825116c20c5489b85350312048c1f285c70bba01942548249092652fa0c4d0f1147239cc89b8535062a1e7c3d08a3d1172322c5198cb11a1a1a648bf8f9b095212bc2018911123a) (ReplayFast.packedGroup 6 0x46bc0c08abf0099033eb848123019e1b44b84882519de28cc51c8d1f1962265447d8189225e157c4628b96819f2f145448b9f0abe10b44128cef02ca1c3c5198631019e049c39288a68247003ca478ba72b16300436881271466037a02ec01100ba04640aa859b02464b8c396816e824700445bd805d02aa05841b68c030da22a744138a331a3e33b400396730f6e1ee41e68b93092e1a7c4bc83290c6a048c89c86f682ab2dec02e836d0bbe15540088161038a1ca4971805311a6055426082cd15be11ac22788290d8e28f440983c5039222e4b7d41c5953a300c3689615037f28ccb39818880bb2dec008800f182e2a746018b450e5a0dcc4128a330f7232c467796730312206c40e86d100b645d402e8b3a83131ee467787b7092e1a7c8c483290c6a54f4630401583122092008c011055a0052010c7b90f6e0c8200ac6290023004400a82670582212c427836d12fe06fc5ca8bb100422dfc3a283252046584c5d541bf802a25fc160836d109e212c13385610fea003c5fb96df17222e9caa28a3105910056007801517762d9c1b68197105228cc00396b8833b214c5c34113801e34c46588d1f17ee2e9cb39800f16be4f745478c73200a47a489984f305a60c8200ac161002a044c935813882c3003c60b40158226004400a8a33001e2de43fd8a69023222b409c4113838a0db40088113017205820c4c8ad146505860078c09281a003c5fb8a990bb62d7c0ce81892b45044e05c800f038a00445e68c092dbe523c007856f001e2fdc34c81130292562c5d3874502c20b220a4c3850291044e0078bf71532176c5af93dd105606241748a330f4a1e9c1938d1f196234c402386f70c6e15ec0c08e10802b2dbc41288291bb61d141b38b4702922d92008c0111096002c008884b032e099c427884b0582158405c800f17ee5b7c5a18b9106e60354192801480230044089828f051206fc007917705e20a34136835523b6214c1d2862d06de32ec19283bd103638820dfc1130015065e00793968227003c0088113032e2ec45988bbb187e067e51987a3000e5ae45da419789ca065c8ed819f04c620ac5198853001e06fc5c3800717ed06fe68f81bf000e393c5a48b2d16fa15e465d41bf801e2d0c5d382b316bd065e00784e507f602e40cb405d80ba125a0cbc00f153230245a18ba706e603543a282c9033a28cc5c88cb10dda2512089c00f002213942cd87050d321fec5bc8b6f16ce2cac5b28745085a209451c89950f6e07148ed87d3168e065c33c920308a6141c4d4872720f237a44c391a108d2101c089405d905228cc6988cb101aa483c34f8581052606fa008c629177a071c5bd91db00ba20a45198d3119da32c40e583cd17f2402c5a283c50021072e0078bf7001e2d0c9ee94b701aa0f020e3c00f27f906fe0df9617064e0ca431a41c5801e525a0cec6d3105628cc6989673033a3d820dfc0d5002906f65c58b492fca2e220ddd2e31d4e30b20d9c5612fc900263388008834b0c041ab92ae833f541c2cc419796562d1c54f8b6482c3049c51941478ac23c7a09fc7b1010320a45198cb1023e347c040912f23120ca431a89bc825f0c4447e8978808318541dd857d0cca47dc6fa90bd00821afa01cc6150f6200e2040c81d105228cc6988cb101020bcc89786d5021f0c8419f86e70865003e421800e81ff199c16b40e5992a2f045f18b5317ce2e146508377011903761bf822f01ca4abc82840d7947622ec51889250cca473404c86b724f502ce2b08cf7077632c42be84290afe3254492896502ca144c05986d10f2a25e419685f90bba17dc44e8099039502ce5e2866523ee47346f986b701fd00b6368873f15fa1bdc3d88197042e00cc89b401b8fa64632007c84501ae003c00d802d01b901063138040805b432c06b802d001e006c4248bbd18162fb4059882510521ca40318ccf04a102ce30a856117261fec5198a39146228ec51e8cb112ca27fc68c88bb117215fc2be85130192108470b8c030db22894aa2810f065a0cac97e959516c21cec9ea80b31c2a180484080d909920822059cb610a26185454e81610cca199c32585c70aee2d142f389b303b22b54213812e805b035c007801b01ba035c5fc802d0c663784059402d80362ef40078bed17f2302c3698a9d01ae28cc51c8a3b147a32c46988965191627fc45d88b92196158430a8c57010225e42be857f085200b40318b7b0056051c2eb872d0167087c601402d81662fb428986150ac21fec198802d244e3824300813f0d4500b60598ba917f22fb43fd81610cce067c601802d04a20de45378b44805b03245d48a9d034a1af40168b61039207645a2838b0549067e5fc87fb043e09440cf81a583ae05f4097840507fe26a417285a0833f2ea454e87fb005a07644cd8b44805b00b435641478aea1e9c65886d32ce61a7c4bc83290c6a160419b93ec82830b8c2d0413f8992150406c88e7136500b63d381828057557cb0c4029805a00a4015924d14d104f66838a7881af06a4007c845001e002a062c72d1671003e422800e80230354966887f0dfd003e00d8bbd001e223400890cb0ac221245c98c0b018a17940878b7b0762035c60186d9144a5f9448a873114662d844a780c910561dac6a48daf233e1ce4103838517521c0c2aa84370876177c02981470599035e00780111092)))) (q (q (q (ReplayFast.packedGroup 6 0x13ba102c00f28a9080e007904a83bb003c96241d7801e32020eac00f2051074e0079664839f003cad041cd801e3b5a0e5c00f2b150726007948e838f003c84f41c5801e1a320dfc00f2dc506e60078f08836f003cb66419f801e4b0a0cec00f2aa1037e00780de8333003ca504197801e520a04dc00f0135064600794de8313003c9bb4181801e51220b7c00f153105960078c0882ab003c1c1413f801e0ce209ac00f1685049e0078bba81b7003c607407f801e300203ac00f17d501b60078ba680d3003c5e6403d801e0f6a017c00f07bd00a60078bf68007003c5af4001801e00045fb80b91986003c0008bf716de001c0ce4001805201b403a800f005e00f403f8beb005201b41608001001e15cc13380390f0e1cb44138a331a3e303c3d888fb12c234c4368812700d2213c5c883251b6225e4188800301b5049e007872d104e28cc68f8c0f11f6099c2b980390f0e048c3d7872d104e28cc19283110da225e468f87b1147622ec51c89ff12c234c425784a901b6260c106960100061bdc21882e10372073c2ee4123801e06da01ec07f005e01b461882670e5a209c5198ced0c321eb442794b2805f003c036884b0ff61b4439682c104ce01fc0148827146628e451e8d1f1a6227fc45c88fb01722fac604805b0f4e207c01783c303ae0b8c19d84050426083401e8316805f003c133872d104e1b44425805b146630243d38d31036e36bc106802e822725e464b815702a501fe036807f2329033e0078325036d01fe036884b017201fa040c9af0a9a1c3203fc00f00da221c0008029058201d4396807f010219fc2de884f0b662e4422983250762033c4fd8d5d047a11442a7865b0155033e2de8d31067a03248a8859503aa193420c831d1a4a1132040c00f0da2099c5e6856700b6585203fc00f1096302454c86d10e5a0b04133869916be01fc40f85670ada2f344cc867f109e16cc5c88453077228dc1d889fb129e1e943d38d6107420d4c3a0878d075501fe368872d0582016c9ff4075801e1fd4600406d801e0584036872d104e28cc5bd800700424ff2036c161198600a45b880070f46133c5c4406387921f42023c4d90f3100f63758948805300a4425800f07f600f43d6803d008e00a202dc00f019d011e00782a6807b00f43fa8028807b003c01482c110965b7c01e800f008e1bc462f81b6808f003c0db800f104e28c4607824f04ce55142b38bcd04aa4e5201ec0290582003c42781908053003c9c080288073003c9f3402b8c761b1c0c285ab0272148c752858e8053003c0148c17007a3042014cbf916f6175c0078c1716c21e8c60581590043214c5c940118aaa1d744054001801e0004248800f00222eec5d880011dbd0046007801100422fdc9f78da916dd00860088063001e00ac000801100520084414873f14664c646fe402b8022018c0078001002217a406f8a3317d6303c54c80290056099c0d4402bace6158401c4029801e4a82008c00f00023b9c0088b6f001e2fdc93588da8023000400882590056099c160836d104e28cc676899d001e099c2b08028805750dc0b04029827e303a008c00100220db4014802b0a9212d41e280bf0e7e2cfc06a86f10dfd00ae1b68020805300440078001181e1e6c604800f00020db42f488271466303c69887b119622a6434c81350f5e2d0c014807f281a044a014c00f104e28ccb398d3119622a645e6948f010201b40234011801e4a84000c05d001e00445b38bbb176200045ca8a1d1466001c5bf8853032d00460088063001e00440148bf717c205545b74029802200040918829146633b40148021233601d2014c00f105228e44ca8a331a6232c454c8ba72b162fac3a2802b2ce623143878f4f024e207436a82f3064100864148a33196234c43dc80211a3e00a40b74021903a016a000c01100c6003c0108bbb00222ebc5b381970002186409c4021801e0044091802117ee2f840aad08b06462e1a010c00f024620a4519802104ce212c2b080b92dbe25e44278164804300444148a331a6233b4658812302aa05843dc8021298a016c0b7872d23362f8a0aac00f002220a45198d3119da32c409181610f7202e48bb815500b64b84a608d9682ab20a45198cb119da0f343dc881f064e0ca431a8581233605520b7c1bf105100860078829146633b41e687b91962207440f83270652008431a872d281e15f20b2c00f064a50aa02dc81b0dae016a087c1390171016e36a805b021d055662e899b27e5048e0d18b7a80bb0ab4314401180220ab400886288043347c6588ced2ce625e43dc83cd033100460108bb100222ecc5b3800f17761cb40cf88248043003c010884b07f6008442580b9001e0044600872d001e008402e884b00223a9c1338561058220ac067ca312a8a06da02ec00f0add013650685868043003c0088b7b00422fdc5f78a850ff6013408c836d105228cc00388ad00b901360078bf71672013418c405d928a2e1a026ca33000e2e1c65880d5234e2512010c7fb0d3200445bd805d2e12048c01088250da2033cb848a331472347c4ca88fb031233b41e68cb12ce644bc12f8373118a1644597402195122e7c216804d10361b5c36a80210e1d048e00797090d321fec54c8ba72b163004368804d904a354c5198a390426083410a8cb1024e265440f88c50d3e01a445e89a90e92) (ReplayFast.packedGroup 6 0x5bfcbf0961314dd00f6010802306da0004133800b109e041c01e807f01b635bc034873325aa0ec4192856721f228cc51c8a31147a25e46988961132a249445c9133026203a410387010842111c036820511d2126465080af023a20f2083c02100460db4000884f001600f403f80db1ade1ccc96a83b1064a43e451c80c913fe148403681070cfe042e2de85b308a6212c0e3410780fe0084011800b01b64b5451d88bb14722654739873302de099c03a80f79096075c090403d8042008c1b68001109e00f407b8b89000e28cc413807d141e5b4207bc03d00930084011836d109e002c024403d8042008c1b68001109e002c5c6803d000e283c51980f68043008431440f7adfe209a010c00b02c22dec6018c1125aa28cca3b8007004103564e5833302f612a2068c6e31c6e14a42e540b580b2002c05a40cf926a0aba05ac38701471e744258388812f002c0518b8c8113212c25840838ace020c338815120fd01c62b0807080fb297c6148b5680931e7442580d0807b2ff45c68b5b0e760562005c03d0092212c0d1836d001501263148b7b06da00f2021c24d053100f601e82ad008500f60218097011200f411187db2e721d4c4438b0f12fe1a44b4989ae807b022402181a3109600f40838828807b010c0d18267007a213c024403d812e010c0d180890446398401e87fb10961a64133884f19aa20a45198a39146228f400389ff124a22e45c48b8b16fa2e0459682570db20b8c45a856700f900f604b82231cc2022402188870346212c133884f007a02d44148a33147228c46768d31000e27fc4928f19194a2e245c58b7d17022d2412b898108ba328478993d50ce2168205ac201045a4ac2044c043012e02243ed89a68113010c0d18089012e221c4278d6f0762033c42581650cfe099c111807f0db202d4093856100b655143988d2d129e0354036833b026a1da4a868d75040e087c0f08efa816b010c05a80968113010c04b884f0346099c11180f70fb61d4c3088d091e5a02240e08cdf009103de04b8043109e068c13380f70093028c02440f7808602d61118e61044d025e111809700861d4c0d180f7105228cc698884f1f7a35ba04bc0430346212c05a8829012e041e133806902ca01fc2b386d900b502d602181a31096088c3fd80b501ee073c03f813504ce20a40b286d900b615840938a3d117228ec68c8a3913fe28cc698881f00ea166c4278d6f036e0ec47f78daf07ca0cf4202879701921484036873905fe168456a821c81c71da42df8521088e433c0ca84c10aa2084a05ac0430346212c1338223109e043405a80f702ca01fc6b7800307621b64192873b02ee016c87c85610192049c2e1852101c503de1558042816b0434021884b109e068c1338a6f105228cc6768d31016a06d40b28d6f00da1b641d883250e720cf491a80c9024e170c071cc6702d102a639c9022813b012c11a4097909e099c4148a331a62001c6528b8517162e043328734803b00745c2409584ba02a2038c61f1c3d010e021824502c218a41328b7a809b057407b82bc8087088c038804d0ea6066c04a809d01c60fb404b839324aa0d7c37d84410085025e04b8e67026d038e111804d033601c404a809d03a21d4c3ef80170a9a288c1a786fa813b088c0268e6700e21d4c122809d1aae1f7409b409d8472085204ac7531cce17545298fdf0dba04141a280e303be4e1a038c223009a09140cd8071013a02540838275020e088c0cd804d048a01c404e83ed0089041e111819b009a0914038809d049e025634080950ea6266c2e481df02160a049e286fd150607fc0a1918d2532065411286c8813b088c3a98d090fbe005cb37968904461d4c1e3881280e316f422887531a121f7c00b967d1b1e22cc11c8215013a1d4cb42968911661c84b358fdf102608cc16e86c100e102763a98d09002e5a243ef86b9020d013611f86a9048a088c04e826902c201345bd40878c3e2ef2026c6e50ff6300c54e8bcf17520f142b3873908ba07ec6798a33147228c451e86230c4a34c44ff8925117232846cf8671009a171c2ee80870b4212a45088981141a044a026c3c505c601342fb409d848a066c111826b0d02300c0b08b7b078a09b45d4873919e6184c30f809d177909b60b085550ed239845de861f0ac233cc70f873b168a09b45b04275872604542e042718b8a1142136c5c50d02077c08580530d8e087c4559527028509ae122819b0446300c0b08b7b078a09a45d4873919e6184c30f800f177909a60b08b7b048a088c7308265a4d62ef212fc07f048749ac5d94037806e012c12182e70e2509762de845084af2e2439c8b7c801f16f42c784492062454404e867d001e35cc26c87d70f320ae4a52424f882a0582024cd6f16fe187c0244245928a08fe0b0862916f6028c5c9423b8e761ce45a5420184024dba11cc78f14523f7a0cdc19b0c5108d630c882e83372dec0b080a317da2e4c0cd8da884470004111884b0515089e44385bd0cfe1c348b086e30a3a3a82112c80d0d8d088e000862880e30eb48399150801f003c038421f801e0e5a0b1c00f02c5086600782388187003c06140a7801e029a10ac00f0d25084e007865c841f003c1d3420d801e4cc20b6c00f02d906d600781b4804b003c01240ab801e02aa024c00f0091006600780188357003c0d54209801e)) (q (ReplayFast.packedGroup 6 0x43207fc827146633b451c89ff17162e145a4819116fe380470a87a90f564f5425480fe823b037400040b1832241045bf40858002002c0588119015e212c3fd82670d16584c4158a3319620184042811d002a2eca08ec82b146632c40308015022720ac5198cb100c228f445c8a31124a28e44ff896512c22ed45d58e81076e0b8c0d08ca10c4a2bb2058c0af0016209c5198cb119da04643fd826701860064082806101620054086d2bd175d041600083812faa15ac077822903ba491c2cb84410209030e000838104ce030c806410784f60002073c0010ed20e04771963913de04041d7819f2352323c0738bae819f182c01b40b5802a2cc204ec2ff27aa0272058ca6d010902be3fa800a814709c432d4085802a2dfa024d3d502fd00d600080ef2faa15ac16e932a8017002c0b04019915e0002005c001001600d40428c03153a2e4c0d48c11076e1ccc6148e810f6628c451e86130c4a187c49288b9177a1ed4074868b092e2d1404f85a1003201246508bce80330004345822f1a065654380858b0031021601a800b18062e4c1db80a3010a2ef2051c001076e2a743fd86e5115e2d8439d81771d0228e451e86190c46189464589ff11722fb43458e61168a2ea4025809f012e161c25482e305fe177204bc30f05a209e2042c61f19e900d601a807782720622020c0010e521cec399971c806b002c020807717262ef454e8c030d3204e460586d9012e402c5e7882925c228cc51c8a31065633b44ff892512062604490892f075211846248035035a19cc0428515192e1c5439d8246812f302c1db8a9d02ea2d1470d8a33147228f467689ff1172240c6708981012e2ea404f873905fe050204fc3e724d1025e30981750cea1da42e285550b661b1c2388185029a1bea041cccf000101de0208b9303aa2a9a022cd030001010600087fb0016010434c82730c7653d40228829147228c4645899513fe300c5d48b45179e1ce422e88af16c2012c2d3849b006e142c2848fb68083002c601800117260edc5f68a9d115e2d8439d81771d0228e4518862f13fe01045e796090272302c9ea81af0bba118c33587c91f6d01060008b930e7605dc51e88b91476346451c89ff17da0edc2cd8a0b027201045a2816b18162ea41f382ff15a9012600085bd25b64b7403b8049050501de22480770206000496e870100e308bc1414061827a29d202dc12516b5016611d8b9f0ea22d5a024c001088e277429040418002111c290804113b9002e0b08bf918061cb44138a330da233b43dc8b930f4602e43d68e8109e628c44928a3913fe002c5e78a9d0272007c2b38ca10c4a28444bc8cf702ae125c023c32d0bc1005e00085d11215002e0b0800b002e2e1c0238bb0802f002c6018bbd17261cb400b8e80808f0edc67a80178c3e043a005c1610002005c97188271466347c47d8a3b001616f496d869908a200f40228c0317262fe45b08b450f5a1b443dc8c111d0202e430986250c461f5c2c9858f095e01ac21089b320c6082c3758979065a0844203808f025a150c33c8ba90206110c55782b5008d01162de863b0b2601142c7401782c2000400585bd1726043c96d845106fe012439482592e12040c2aa8aaf045612dc00b91b50496023a024c00704c2209c5198a311a3e33b44b08c0317f21b443dc83b719c2184c31286230b1e108437b8217065633dc0f68aca808b19d4228818d284616ac09c8ea509a605c2020c6432231002e0058160807b00040d297d480172e4c1db810f001600865fc872d1805002e679861917d9001e1988001800202d4314400180020b045bd400180160db4000800701b600f4022882900421d34001804902c10086003803d024e0db4005804500d220a451e88b9147622ec5188925146632c40e480db00021b94010870502c2099c08f80410092000c18a814b024620a451e88b91462249451c8e73146634c41d8832501d236bc2028abf03b6243c48885a10a2a1ba2024c267147a22e4518892500d2072400580db00424edc6138c6d00921f9422981351ade059402d820f0b4a0ec407486df0dc219bc0024049a76e09546138ed308a63a5a022c007007a049c00580db02de00841b680010dca01244138a3302c234c4133812901621584425884f00da01140b2805b1ade0184bef80030dbe1b8440e83b11fa21f9a024c74d0e96000c49b806c807b0db4005800701b600040108e6700da1d2c4138a3312c234c40b7803d00d20584133884f1ade0ec41928daf204601240b2856903e21e7c16887910e820eaa024c0071096058201ec021001605849d780b10dc601143438393027e00fc04f40078016016401e836d1986001c3ce804880b3213c05e4049ae962e4a01ec36d0016304442780968047188c31284970e82033a010c02300160e1c02c80a30041008e010802304ce002c01e804900fe036c093873325aa15844258a3913fe01fc01080230016075c0e381c50e0e016a024c03d0042008c13380490486002c0108267004601c480583c506da1ccc96a87b319e628cc51c8a3d0c32187c3128d3112ca27fc45c8bab14ea1ed43ce84a9092e12bc06a891107ba542c0a98979067604bc23692cd01060c542ce4071a4d62eda024c021004600f4133825f0092008401183c5007a0db4133800b17fa2edc4ce861f00e229246798b3f1a1a) (ReplayFast.packedGroup 6 0x2a040ce81171901ee4148a3319da0fba039c84b04190076002800b04ce00740b7807f01b601d4399807300f601b44168a39147639cc4ca88bb01ed01ee003807504ce014c09380df0c2a086451d80c3117601a428980d680e7007403f800501b61ccc03a816f0016099c0148c29146628e45188a3b1ce626544ff88bb004a01b43d880ba804b2494014807f0e6601d46b78267004a049c30a806f01650096000807504ce03bc075838100de5f54523806903fe4fdc8e6401d800a002c01280af00e65bfc4138a33146233b4492810504ce030c00e90fb021901ce00280af004a002c2448053010a5f845198a39146228f46588ced1ce6249445c82670186010403980e5175d01ce133861907dd014e6ad80008093187c2b09252807b2a4400a8bb6804b0004002800b04ce0094b7f8827146632c46768031045e13543808421016239340864031aafe1864a56402580020014005826701d6340c12c8f03104e28cc676957f0c3e0432002c00b04ce212c018807f1ade059401e80250006014c09a804900f601b404a813500da012c03f873b0d32212c0b287fb04ce02040348205050e1ef43e587c9000a263c3bc81b1139a182a002c26700d2159c03f8205026a01b439d884b02ca1b6463a89250e220664728823d0482198c07c800506ca101c4d784830a9a14bc1618072812b012c39d86d902de049c7038a33147228c46588c8b132a025c050407b826a000c39d88871096059436c816f04ce155405187691cc201a404a882b06560cb451c8a3d13fe06c49ea86a51f261c2a024c03100a604d403f802500061cec01e86990016212c0b286d91ade05bc3fd8267005201240368e07146628e45188a3d1962322c4ca89ff0f4e0bfc0508127010201a410281b1006d0126014813500fe000c39d8887109605940b782670aaa028c034856703765854195832d146628e45188a3b147a347c658896513fe24940d893d500921a940938d5d0b4a3c4c2e8823d01f2198c1b283f31fed014e01880250006002c01e888700fe212c0b28d6f00a6041c000806d0e7605bc133868b2c26049c034809510560cb451c8a31147627fc492807a80a700c403f8025000600f40058d6f00521cec425816502de099c01a9613024e01a4b0a8095146628e451d832b065a347c658896513fe0122012c03d006201fc0058053110e009405180aa80a70004457803d006201fc005800100521cb41c5884b02ca1b6413380352c2618e4093814700da072c4d88d2c807b001c018800b109605946b7807f02de099c03a805300061cec01e8135039e037c5198a39146228ec51e8c8b13fe249468c88bb1172044c08f806d00960bfc8fc81e715aa06b428983e71f765444165411f839e04d403a87fb09121da46108cb102de049c2b08615034e3854356866709d2498c0c14113800e009c089403d8062014c001807500fe002c133803d023e01b47018a31124a47e40618068823f00f43b48001007a014c01880750016099c1c080c3020a27bc0348127248e1994877403d80a600c4005826700525bcc5198cb1022600f4037811d835601b2089c001016b212c088406f8b720002029c019000e00c4029800b004e0092029c001115e0004018807f0016099c014872d104e28cc658805300da05b403781aa80a7000403a877701d6014c09391e714de01a204ac1b3024d00c60578031016a025401880af0016099c730811d01fe1cec5c48bb304a620a207fcb29169a2d24073c61f0822386a04ac00b015e00c404a80cf910e041c05ac01900b1025601880af0016099c4148a3319da000439480e7199e0162042c00b04ce369c0da4031815e0064042809501fe20ac51d8d1914c228c44928a3913fe26546458a3319da002c42580310d3202bc37287fb04ce02d42b980cf02262fec5ab8b3b178a2e7ca9487ab0096188c31284a9095e26ac4c192031e3a10d42a1866f21a5044e4158a3b1a32298451e88b91462249451c89ff191628cc4b289611d020edc31186250226068417189810b420bfc6508b9682272d6459e8ba10b0e012c04b40cf97122cb45c08b7d1692117465080ce81ff002c4258085012a02bc3b48e61010602d64158a3319da002c13380b50a2e03cc08940b5905628cc65880611462249451c89ff0016099c0a38b8917162cb45c08b4916fe328430593d52c2e2bb2018c00b04ce209c5198a39146228ec51e8ced13fe249468c88b9036a047c53080311d020edc30c8625013e2f945e0898105c632842d04031904e2e2c5c28b810f521b640184095801603fc040811d0016021407f80a310961fec133882b146633b404a80b51766187ca9440b5905628ec68c8a61147a22e451c89ff016a3a041db86250c3e027c5da8b9505c6260417f85a0812b20ac519896519da32c40058267165a2df45a48b7f1c02187c2b0857f2fbe46a40de857d019a0b4c33b81f503de4cda040c8870102025208ec019015d028e33f8887014503fe04280af0016212c1338827146628e451d8a3d19da27fc68c88b9036a03fc5308019023a047c74086190c4618945f28b5317360edc3d593d505fe027c08d411f966e18640ce411d904e28ec68c8a61117628e44ff8a3319da2e2c5c28b2d16fa2d2464783c9013903fe4138a3b1a3228cc676884b0ff6099c3b48c2114c202d408e80ff01e6))) (q (q (ReplayFast.packedGroup 6 0x76003800501960554002801d003e20a45198cb119da009cab68e1708424fca013c75d0fa6476c7eb8e911022203c18f855105aa52d200fc01d02aa00143ae847522ee20a45198ced2ada309ca1d82b6803b05540028e67017200043ae87d322223f5c12d846f101e023c253849f0b29002e077838124aa291a002c053003e01fc00e800b000a036c399805e803b000400f8027026a014c034800b04ce159c00280db00fe1ccc6b7816f003a1a64244882d146628e45188a3d1a3e32c44b28e73124a22e40d88ca100ce049c030802d005200cc001822f2b2a1dc406481fc80671ccc18a8033009d019e09a80db00fe1ccc4168267147a06c4133807f01b61ccc4168a31124a328451c89ff1466159c0b78067141e000c42581d702ca542c0e28a25065a121a033c0010ba201fc399882d147a22e451c89ff146205bc01486d119ee4624196806700061bbc35292db020603a41d7952e80cf01fc01486d10e6620b451e88b91462249451c89ff02de0c5403385a51aba17dc07c823d0b420d941f18b0480cf118435284872e19014e00f8027026a001406d807f0e6635bc00e800b00a620b451c89ff00ce000406d806d00fe1ccc4168a33024e021451c8995196228c40b7826701ba000c42581650db21e8405040678cfe042c03f4053803e009c09a800501b635bc03f801d0016099c02981270a6e28f40308085000204d403f80db0a6e28e44ff8e7309121ccc0b7869901ba000c18a884b03ae05940e391370f42059a030c14f0c420ed44674053800219fc2e280db0b664b6c229810300a6111c99140538e6600a429b86d1147227fc0e6870a804f001400f80db00fe1ccc005802700a6017e4168a3913fe212c0cb40538002007c0138069000a002c00e807f1ade036c399816f0d32099c2448053024e037c5198a39146228f468f8cb112ca39cc49288b9194200b40148d03011a000a016c007124a32842b387330da210bc67b92e1065a00b403383b5297e03a40c74053800200742ef801f00fe014c34b96f32faa15ac51982070302347c0df84210181009e002800b003a009c03a8084803f0004002800b04ce007c02f80612dfe209c5198cb100fa402c038801f001601f48058073000a0184b7f882714763464530826700f61ecc51e88b91462249451c89ff146633b45d98b7f172a2eac59887b519c20edc22e8e5119420354074973103c501f600280612dfe209c0058267146633b4040800100e6001403096ff104e28ec68c801f14c2002c133807b0f6628f445c8a391ce628cc676805f17662dfc5ca8b310f6a33841db80dd01aa1894074809f01fe44dc24b85350b4101c630f857d08421c0403886fa80eb0004245828306f90186002800b04ce20a45198ced0102007c03a800500e620a45198cb100c228f445c8a31124a28e47398ced0016099c03d8489003a1a645d98b7f0ba62eac59883b703621ed467087b3194203543128313016d01d6000800b003e01cc02f801d0b8a037403a407b971a2edc0738b3e80eb0074005867f000a007c13380ff00ea01f45198a39147a33b473988b900f6020630f83ee80f701d43a687b3003e00745d98a7516fe0edc18a8e810f6a035420286132fc644da03ac01f000a002c1338bfd176e1cec30f808080e7001400f800b105228cc6588ced0002099c1c0807323520ebc0524073909606e2013c06f0015007e0008007000a009cb7f8827147a22e451d8d191462249451c8c8b1ce628cc676801f0dca007400582670d1602543d9807514c202243da807b012e189403984af16762e7c07a8b57123a086c02581eb1c1d025e00280272dfe209c5198ced07de002a039c7b514c2099c312849709520edc06a80e9012e027c2d08ca100e5025e5978b2916664ed489b86890db501ee03d800080eb000434580751096184c2f640958002007c00e868b0016001401396ff104e28f445c8a31124a28e44ff899519161a641338bfd171a2cfc5d18081076e184c04f807517921174650803716b601ee1179595012a345a03ac0010b7a337c08a858f25b608841044027803e00742238fab00024c8c958401f80f6002c133800504b2209c5198ced2afe189431186131a3e23ec00e8075003e38343da8497215a42ec51e88b91462249413380850f5a2f0c1db809f194203a42d0401f800e001412c8827147227fc5198ced1a3e28c4005826717e62ff45c6801f17461b4419580a9004e2f2203dc01d000a09644138a3319da55fc309801703d2122400582670c4a188c68f88fb147227fc518869900ea007c3da84a900f6025485d90ad104e28c44928a391ce64be44d5860b1942079429f88070f5a52f204ac00106fe08da03dc5d10cfe337c08a90cd22a2463c076401f800e099cabf86250c46096447d892517e62ff45c686d10f721e8c00f8497095e009c50886eb17922454650832d02ae178203ad4f50001017e00580052329007603d801d001600146b7813500fe036c399882d147a22e451d88bb14722654739807500be000403f80db0e6605bc13380950006340c07b806c812b05bc50a92ff1142073489b405f80f6002c0028d6f003a04d403f807501b61ccc4168267005228ec45d8a31124a05bc04280690ace47348fb809908c233dc07d805e810b001c013407b800a002c13380850c3201ea042c0051622) (ReplayFast.packedGroup 6 0x7e00580190022007c3a98020803f0004601801117522fb4001800b0032006c1288827146224940118a0b02be007a011c001070209445de81d519e20ebc1a6834b019206943244021802e00fa00fc001031615ac321891a8023002c00180011dc6062a005c16100130c8c0014005928a000e000800506ce002c13380032a2a0024008822f2b2a57c40c9802f05b6010c42585e3003e00643ce807a803f345c0004011809e0026001800506f204d2001c0070016001400480110042011c00180cb0059000e00280110042011c011800b04ce000c00f861f19e21e744258ebc8043001c008800b004200940658058804b002c3fd80050022008c1b38009004a4b941338003003e04642f580148043000400280110046007c00480030016099c1b387691dc627bcb1c8101075e00ac8d48a4919b200c406780208063456c0fc4021800a004401183670016002401292e504ce0084923873b01f247345a9402b80020044002836700121da4771963902020ebc011800b04ce000c3aa801e804b40340004023800e0044004800b01960412008c0010012002c133822f09aa340c0088023024e036c03695950ac21d2cb954023800200440048d0309aa046400582672be24f041d796ff19e200f43ce861f2bc1004600088af0013001402880010232002c011826f091600c40048093147228c44ca89ff124a0094014812701b601b403480d3002201fa012c093146633b425a800b04ce00f4012802a80130004011848b04de00c40058267028e098408c800506ce212caae8ea72e1202e4014812700da01a403f81cb08ba38744e289fb033204ac00485a48063008c00580a72329009687d8ee08047009401184b50016099c4128a3319da212c018809a8047009400582671096014caae9709104a28cc65880b90045014e000800b10960094bea856b01a206040ee849d089a10640458110804b000400582670c1a014c09d8825146628e45188a3b19da27fc45d8031004a036a029c001001601bc30680b480a3002c4258202809f1fd4005c00500160942023c37716b5002e0008047009e002caca95f10302064c921805108963a22028c0011a06002a027c001000a011c1b3800b045e565468195f1184603c402b808f13ea00ba005c005008e002c1bc81d2808f00040058047281a02fc12a935b120250b4288872728be013c0b0800100164f0425a8825146633b405c957f010e04e2027c0012faa15ac0ee8132808f0004005804700a208bcaca8d0301925bfc3808421009e122c4128a3319625da2028c00b2f29013e00581a8808f0004005826f035101063999348805b01049a44023823a00a2005c00506ce002c8bd825080170014005825080430ddc5ab401f86ee2d32009c1870001002e00280510002007c009826100161fec08c863900325c2460188251462249451c89ff132a1a645e78bf91752402c5de845d15361b446cf8c970bee045a00fc001000a002c245805080270004002800b04de0142001c3770005002e002825102c2007c000800b000a22bc009970901d60de40628b3a802700044128a3319da004c5f6935f0ad5007e00f80190041007e4128a3319da2e4c0ea8ce080270144002400b800222bc08740058016007400240118002099c2b3825526b624041f980f9264a36aa005c161000a0074008800b005a004c0118a3319da007c5de94732351007e03b8013800a0044009821500020044005802d000a1d4c4f78013002e4f0470b903f007e1d4c00b82f71fbe385c1a2867b003e16ac03c843f02c500fe0aa91e50aad00b6a398001001600fc008800527820d1c4138a3b1a32011c3458a61147a22e451c8c8b146633b4016870510ba13cc3128c1117262d143da84af16c22ea4032804b062a03a41244047835200fe0028011005a004c10a402d805a04e4a3b402d80020014008800b0ea6005c009910300f203c432385970882362c04880c72ed616acb45978d03865aa2011c00101fa209a00dcb610ea22ea2009c753002e1e3c0fb801a802302e4425943d0026212c09c8787001600441318827146628e45188961124a2a745c98bf917522f3c74083b70ace1ee467b80230daa109422a90d30be6105a011c6250c46125c02380228027212c09c800b00260044131802b01e62ef2015cb7d16fe39ec5c34013909604e4005800523b6098c4138a3319da004c5c992bd17d9004e00087d30b7a00fc22882bf08f607cc15c8391002500468ed800480170014005802b1cce0044133884b08ca20a2008c00b031200140158e67027200b40a380871f1a10840084033a7820002016c0050056002c0ad81a88057001c00280cb001650f2013c4090001007600380ca8017001400e897f0015005eb1c8000802320a45198cb119da15f442e83b716fd002e000801d0aaa00143ae84e5004e002c00b8055105228cc6588011082658e477184bb0076456c03c84db003e051c0438e17084215f45de401f85ee19ec0b94011800a007405c80270aaa1d743e98fd71d223a640088c64802f0004002801d0aaa1d742ef8381007649540ef8109028a0384237861d0b05002e01385d10016007c02a8473042a17442aa875d0c7600ac00b867b1b1d009e000825506fe1caa00fc0010aaa1d742e894ed2222096c00b808f256256a474c400b8002399c3ae81490015)) (q (ReplayFast.packedGroup 5 0x3c001800700021ca400b8ee30076456c017807907da0132007c00300160024000800d1cce213c00d400d801600cc0068001096a009c005400d801600cc05c91db00170074005800d0001002e00580010e52020a006c6611805002e004800100521cb403f40018006213c0b080010022002c00985e30f3a0de459f400b8016004400c95148003004ca3b800d000a209c0058001146632c45de861f220a4102006c0050022209c51d8d19001600045308a3919161b94733800d0066018c5a28b6118222ea418a92790f661ed4025827703d612bc48e802a801b399c00880030ea600648818017005e01e4016804f004a081c5a28b6117524cdc11e918d0e461f7c769815d1da1001e01987530fa6104c37d85cf0e3d0006000801328ed000600980010022001c4138a33196204f451e88b91462249451c89ff19da002c6018b4518162f3c7008c79001a2bb48f98004801b4f541718b61075e015a003c001104e28cc676801300222d147008c0b18061b6454e859b147227fc4b28cb100060e544a2861f0ac2469c0218a25019a260442a8015000e261c5b0800d03de5cc40fa93370a1900065de800b0032000400987fb104e28e44ff89951916004454e8c03168a2d846058bcf18f2003c7308ba908ba169c01b400f904e28e44ff8c7927aa28f445c8003072a07643d49263001e012c22e81790b4e046a007c00f0cda0fa400f400f947622ec6868e8d0f0900060098bbd001600440018019128a003c73085bd0001003e0088827147634645308055117628e44ff800b01c6300c5a28b6118162fb45d48063013900062288047001e22fc326802100624914000400b8006213c005401d909e000a008c0110006213c0b0401390a6000a008c0130022000c00e80bc803f21e408d4013802600440208258802700d400f80390006014c271803f007a1e743da884f0026051c5de861f04a22a740118824807b004408c803c807f000c00882670179007e01c80130022000c028801f008a00fc38080c9084220945198a3910a632c44ff84d729fa160201ac03500b10106b7f80450082016a011ccf11466259401140138026016201cc0110072000a011c119198a05f403584af1346238c287802280b30044001884f035100e642980388023000c4278010800327740004057abe20002029c18b0001014626a8000809f3a140004047a5b60002021ce13000100fe95280008063515c000402f879e0002003c007065d00b607880008057001c10d402586a20002011c00701b100861188000803f08bc000401586fe0002008c1610002002c00c87fb0232004454e801b003e001400a868b1779) (ReplayFast.packedGroup 1 0x5d0006213c0b080010e5200440068009000e54544148a33196201240024007800e003c00680ad0001001e000800d0006213c00d80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h63 h64 h91 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2869,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3791,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R u32 Z1611 32) u64 64),Z4156,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u7 Z295 7),Z3293,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3923,Z981,Z981⟩,Z1795,Z2415⟩,⟨⟨(R Z498 u27 27),Z3443,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1952 u118 118),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3633,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1404 91),Z4080,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R (R Z2141 u44 44) u58 58),Z2697⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3832,Z873,Z873⟩,Z1693,Z2336⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3320,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,Z1827,Z2450⟩,⟨⟨Z533,Z3498,Z533,Z533⟩,⟨(R Z1213 u96 96),Z4011,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1994 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3666,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1442,Z4108,Z1442,Z1442⟩,(R Z2192 u44 44),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3868,Z902,Z902⟩,Z1727,Z2359⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3959,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1851,Z2475⟩,⟨⟨Z574,Z3540,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4029,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2034,Z2659⟩,⟨⟨(R u71 Z729 71),Z3715,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u32 Z1492 32),Z4124,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2252,Z2809⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 Z3188 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z3903,Z951,Z951⟩,Z1760,Z2381⟩,⟨⟨Z450,Z3413,Z450,Z450⟩,⟨Z1110,Z3975,Z1110,Z1110⟩,(R Z1904 u69 69),(R u57 Z2506 57)⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z4047 u63 63),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u57 Z2070 57),Z2681⟩,⟨⟨Z778,Z3759,Z778,Z778⟩,⟨(R Z1533 u96 96),Z4140,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2268,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3816,Z847,Z847⟩,⟨(R u1 Z1644 1),Z4160,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3301,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3927,Z985,Z985⟩,Z1799,Z2420⟩,⟨⟨(R u91 Z506 91),Z3458,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u32 Z1168 32),Z3999,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1967 7),Z2613⟩,⟨⟨(R u70 Z667 70),Z3644,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1411 91),Z4084,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2156,(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3839,Z880,Z880⟩,Z1701,Z2341⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3324,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨(R Z551 u44 44),Z3508,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1226 57),Z4015,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2002 71),Z2647⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1452 u61 61),(R Z4112 u63 63),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2196 u59 59),(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z141,(R u125 (R u121 Z3138 121) 125),Z141,Z141⟩,⟨(R Z924 u27 27),Z3876,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1736,Z2363⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3963,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1866,Z2484⟩,⟨⟨Z578,Z3547,Z578,Z578⟩,⟨Z1312,Z4034,Z1312,Z1312⟩,Z2042,Z2663⟩,⟨⟨Z739,Z3721,Z739,Z739⟩,⟨(R u32 Z1497 32),Z4128,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2256,Z2818⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 Z3240 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z3907,Z958,Z958⟩,Z1772,Z2386⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨(R u7 Z1122 7),Z3979,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),(R u54 Z2547 54)⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1386 32),Z4053,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u57 Z2078 57),Z2685⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨(R (R Z1560 u27 27) u63 63),Z4144,(R (R Z1560 u27 27) u63 63),(R (R Z1560 u27 27) u63 63)⟩,Z2273,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2907 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3824,Z858,Z858⟩,⟨(R u1 Z1655 1),(R Z4164 u63 63),(R u1 Z1655 1),(R u1 Z1655 1)⟩,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z309 71),(R Z3312 u96 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z3931,Z990,Z990⟩,Z1811,Z2430⟩,⟨⟨Z513,Z3470,Z513,Z513⟩,⟨Z1176,Z4003,Z1176,Z1176⟩,(R u7 Z1974 7),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3653,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1421,Z4088,Z1421,Z1421⟩,(R Z2165 u105 105),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3858,Z889,Z889⟩,Z1715,Z2346⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1031,Z3947,Z1031,Z1031⟩,Z1837,Z2463⟩,⟨⟨Z556,Z3514,Z556,Z556⟩,⟨Z1269,Z4021,Z1269,Z1269⟩,Z2011,Z2651⟩,⟨⟨Z709,Z3694,Z709,Z709⟩,⟨(R u32 Z1482 32),Z4116,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2214,(R u54 Z2766 54)⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3148 121) 125),Z164,Z164⟩,⟨(R u91 Z929 91),Z3881,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1745,Z2368⟩,⟨⟨Z433,Z3382,Z433,Z433⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3967,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨Z593,Z3564,Z593,Z593⟩,⟨(R (R Z1320 u89 89) u122 122),Z4039,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2049,Z2667⟩,⟨⟨(R u32 Z749 32),Z3735,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1513,Z4132,Z1513,Z1513⟩,Z2260,(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3247,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3915,Z973,Z973⟩,Z1777,Z2395⟩,⟨⟨Z466,Z3430,Z466,Z466⟩,⟨(R u7 Z1130 7),Z3983,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2554 54)⟩,⟨⟨(R u6 Z635 6),Z3616,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4057,Z1390,Z1390⟩,Z2086,Z2689⟩,⟨⟨(R u1 Z802 1),Z3778,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u91 Z1578 91),Z4148,(R u91 Z1578 91),(R u91 Z1578 91)⟩,Z2277,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2911 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3828,Z868,Z868⟩,(R u65 Z1670 65),Z2332⟩,⟨⟨(R u71 Z313 71),(R Z3316 u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3935,Z999,Z999⟩,(R Z1823 u44 44),Z2435⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,⟨Z1193,Z4007,Z1193,Z1193⟩,Z1979,Z2627⟩,⟨⟨Z682,Z3660,Z682,Z682⟩,⟨Z1434,Z4104,Z1434,Z1434⟩,(R Z2169 u122 122),(R (R Z2749 u113 113) u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3862,Z896,Z896⟩,Z1721,Z2354⟩,⟨⟨(R u1 Z382 1),Z3339,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1043,Z3955,Z1043,Z1043⟩,Z1847,Z2469⟩,⟨⟨Z562,Z3521,Z562,Z562⟩,⟨Z1290,Z4025,Z1290,Z1290⟩,Z2022,Z2655⟩,⟨⟨(R u71 Z721 71),Z3708,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1486,Z4120,Z1486,Z1486⟩,(R Z2221 u123 123),(R u54 Z2771 54)⟩⟩,⟨⟨⟨Z190,Z3158,Z190,Z190⟩,⟨Z937,Z3899,Z937,Z937⟩,Z1751,Z2374⟩,⟨⟨Z442,Z3388,Z442,Z442⟩,⟨(R u70 Z1095 70),Z3971,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1900 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R Z602 u5 5),Z3570,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1356 91),Z4043,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2060,Z2677⟩,⟨⟨(R u32 Z758 32),Z3749,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R Z1528 u96 96),Z4136,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2264,Z2836⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3257,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z3919,Z977,Z977⟩,Z1784,Z2411⟩,⟨⟨Z474,Z3436,Z474,Z474⟩,⟨(R u71 Z1146 71),Z3991,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨(R u6 Z647 6),Z3620,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1394 32),Z4061,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2126,Z2693⟩,⟨⟨(R u1 Z809 1),Z3784,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u32 Z1595 32),(R Z4152 u63 63),(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2283,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2872 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R u32 Z1612 32) u64 64),(R Z4157 u63 63),(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u7 Z296 7),Z3295,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3924,Z982,Z982⟩,Z1796,Z2416⟩,⟨⟨(R Z500 u27 27),Z3445,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1958,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z656,Z3635,Z656,Z656⟩,⟨(R u91 Z1405 91),Z4081,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R Z2142 u58 58),Z2698⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3833,Z875,Z875⟩,Z1695,Z2337⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3321,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1828,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z538,Z3500,Z538,Z538⟩,⟨(R Z1214 u96 96),Z4012,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1997 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1445,Z4109,Z1445,Z1445⟩,(R (R Z2193 u44 44) u59 59),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3873,Z905,Z905⟩,Z1730,Z2360⟩,⟨⟨(R u65 Z399 65),Z3359,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3960,Z1057,Z1057⟩,Z1852,Z2478⟩,⟨⟨Z575,Z3543,Z575,Z575⟩,⟨(R Z1295 u58 58),Z4030,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2035,Z2660⟩,⟨⟨(R u71 Z730 71),Z3716,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u32 Z1493 32),Z4125,(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2253,Z2810⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3200,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z3904,Z952,Z952⟩,Z1763,Z2382⟩,⟨⟨Z451,Z3415,Z451,Z451⟩,⟨(R u7 Z1116 7),Z3976,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1905,Z2511⟩,⟨⟨Z618,Z3593,Z618,Z618⟩,⟨(R (R u91 Z1373 91) u123 123),Z4049,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2072 57),Z2682⟩,⟨⟨(R Z786 u96 96),Z3760,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1534,Z4141,Z1534,Z1534⟩,Z2269,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3817,Z849,Z849⟩,⟨(R u1 Z1647 1),(R Z4161 u63 63),(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R u125 Z2305 125)⟩,⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3928,Z986,Z986⟩,Z1800,Z2421⟩,⟨⟨Z507,Z3462,Z507,Z507⟩,⟨Z1170,Z4000,Z1170,Z1170⟩,(R u7 Z1968 7),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3647,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4085,Z1415,Z1415⟩,Z2158,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3840,Z882,Z882⟩,Z1704,Z2342⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3325,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,Z1834,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3509,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4016,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2003 71),Z2648⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1453 u61 61),Z4113,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2201,(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3142 121) 125),Z161,Z161⟩,⟨Z925,Z3877,Z925,Z925⟩,Z1741,Z2365⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u6 Z1069 6),Z3964,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1869,Z2485⟩,⟨⟨Z579,Z3550,Z579,Z579⟩,⟨(R (R Z1317 u89 89) u122 122),Z4036,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2043,Z2664⟩,⟨⟨(R u32 Z742 32),Z3722,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨Z1499,Z4129,Z1499,Z1499⟩,Z2257,Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 Z3241 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z3908,Z963,Z963⟩,Z1773,Z2387⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨(R u7 Z1124 7),Z3980,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1920 6),(R u54 Z2548 54)⟩,⟨⟨(R Z630 u69 69),Z3613,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u32 Z1387 32),Z4054,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2080 57),Z2686⟩,⟨⟨(R u1 Z795 1),Z3764,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u91 Z1571 91),Z4145,(R u91 Z1571 91),(R u91 Z1571 91)⟩,Z2274,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2908 u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3825,Z860,Z860⟩,⟨(R u1 Z1656 1),Z4165,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2329⟩,⟨⟨(R u71 Z310 71),(R Z3313 u96 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z3932,Z993,Z993⟩,Z1812,Z2432⟩,⟨⟨(R u91 Z516 91),Z3472,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u32 Z1178 32),Z4004,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1976 7),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3654,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1427 u96 96),(R Z4089 u63 63),(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R Z2166 u105 105) u122 122),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3859,Z892,Z892⟩,Z1716,Z2348⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3948,Z1035,Z1035⟩,Z1839,Z2464⟩,⟨⟨Z557,Z3515,Z557,Z557⟩,⟨Z1274,Z4022,Z1274,Z1274⟩,Z2016,Z2652⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1483 32),Z4117,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2217 u105 105) u123 123),(R u54 Z2767 54)⟩⟩,⟨⟨⟨Z187,(R u125 (R u121 Z3149 121) 125),Z187,Z187⟩,⟨Z931,Z3895,Z931,Z931⟩,Z1746,Z2369⟩,⟨⟨Z434,Z3384,Z434,Z434⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3968,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨Z596,Z3566,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4040,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2051,Z2674⟩,⟨⟨(R u32 Z751 32),Z3737,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1514,Z4133,Z1514,Z1514⟩,Z2261,Z2833⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3251 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3916,Z974,Z974⟩,Z1778,(R Z2406 u63 63)⟩,⟨⟨Z468,Z3432,Z468,Z468⟩,⟨Z1132,Z3984,Z1132,Z1132⟩,(R u54 (R u6 Z1925 6) 54),Z2557⟩,⟨⟨(R u6 Z638 6),Z3617,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z4058,Z1391,Z1391⟩,Z2117,Z2690⟩,⟨⟨(R u1 Z804 1),Z3780,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u91 Z1579 91),Z4149,(R u91 Z1579 91),(R u91 Z1579 91)⟩,Z2278,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2926 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3829,Z870,Z870⟩,(R u65 Z1673 65),Z2333⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3317,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,(R Z1824 u44 44),Z2437⟩,⟨⟨Z528,Z3489,Z528,Z528⟩,⟨Z1196,Z4008,Z1196,Z1196⟩,(R u71 Z1988 71),Z2630⟩,⟨⟨Z686,Z3661,Z686,Z686⟩,⟨Z1436,Z4105,Z1436,Z1436⟩,Z2170,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3863,Z897,Z897⟩,Z1722,Z2356⟩,⟨⟨(R u1 Z385 1),Z3341,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1848,Z2471⟩,⟨⟨Z566,Z3522,Z566,Z566⟩,⟨(R Z1291 u58 58),Z4026,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2025,Z2656⟩,⟨⟨(R u71 Z723 71),Z3710,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1487,Z4121,Z1487,Z1487⟩,(R (R Z2222 u105 105) u123 123),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u54 Z3178 54),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z939 91),Z3900,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1752,Z2377⟩,⟨⟨Z443,Z3390,Z443,Z443⟩,⟨(R u70 Z1097 70),Z3972,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1901 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z607,Z3581,Z607,Z607⟩,⟨(R u91 Z1365 91),Z4044,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2061,Z2678⟩,⟨⟨Z761,Z3750,Z761,Z761⟩,⟨(R Z1529 u96 96),Z4137,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2265,Z2837⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3262 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z3920,Z978,Z978⟩,Z1786,Z2412⟩,⟨⟨Z478,Z3437,Z478,Z478⟩,⟨(R u71 Z1148 71),Z3992,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1944 70),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3627,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1395,(R Z4062 u63 63),Z1395,Z1395⟩,Z2135,Z2694⟩,⟨⟨(R u1 Z811 1),Z3786,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u32 Z1601 32),Z4153,(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2285,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u54 Z2875 54),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3803,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R u32 Z1613 32) u64 64),Z4158,(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,(R Z2300 u61 61)⟩,⟨⟨(R u7 Z297 7),Z3296,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z3925,Z983,Z983⟩,Z1797,Z2418⟩,⟨⟨(R u91 Z503 91),Z3446,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1156 71),Z3997,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨(R u70 Z661 70),Z3641,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1409 91),Z4082,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R (R Z2143 u44 44) u58 58),Z2699⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z35,Z35⟩,⟨Z876,Z3835,Z876,Z876⟩,Z1696,Z2339⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3322,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1005,Z3941,Z1005,Z1005⟩,Z1829,(R Z2457 u44 44)⟩,⟨⟨Z548,Z3501,Z548,Z548⟩,⟨(R u57 Z1223 57),(R Z4013 u63 63),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1999 71),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3680,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1450 u61 61),Z4110,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2194 u44 44) u59 59),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3874,Z911,Z911⟩,Z1731,Z2361⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3961,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1860,Z2482⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨Z1306,(R Z4031 u63 63),Z1306,Z1306⟩,Z2038,Z2661⟩,⟨⟨(R u71 Z732 71),Z3718,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1494 32),Z4126,(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2254,Z2812⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3210 u118 118) u122 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z954,Z3905,Z954,Z954⟩,Z1768,Z2383⟩,⟨⟨Z453,Z3417,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z3977 u63 63),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨Z619,Z3596,Z619,Z619⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4051,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u57 Z2074 57),Z2683⟩,⟨⟨(R Z789 u96 96),Z3761,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R u32 Z1536 32),Z4142,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2271,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3818,Z854,Z854⟩,⟨(R u1 Z1649 1),Z4162,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R u125 Z2316 125)⟩,⟨⟨(R u71 Z303 71),Z3304,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z3929,Z987,Z987⟩,Z1803,Z2425⟩,⟨⟨(R u91 Z510 91),Z3467,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u32 Z1172 32),Z4001,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1971 7),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3651,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4086,Z1416,Z1416⟩,Z2161,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3841,Z884,Z884⟩,Z1707,Z2343⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3327,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z3945,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1835,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3510,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4018,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2004 71),Z2649⟩,⟨⟨(R u7 Z704 7),Z3691,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1475 u89 89),Z4114,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2203,(R u54 Z2764 54)⟩⟩,⟨⟨⟨Z162,(R u125 (R u121 Z3143 121) 125),Z162,Z162⟩,⟨(R u91 Z926 91),Z3878,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1742,Z2366⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3965,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1874 u5 5),Z2486⟩,⟨⟨Z580,Z3557,Z580,Z580⟩,⟨(R (R Z1318 u89 89) u122 122),Z4037,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2045,Z2665⟩,⟨⟨(R u32 Z745 32),Z3724,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1500,Z4130,Z1500,Z1500⟩,Z2258,(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3245,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z964,Z3911,Z964,Z964⟩,Z1774,Z2389⟩,⟨⟨Z460,Z3425,Z460,Z460⟩,⟨(R u7 Z1127 7),Z3981,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u54 (R u6 Z1921 6) 54),Z2551⟩,⟨⟨(R Z631 u69 69),Z3614,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u32 Z1388 32),Z4055,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2081 57),Z2687⟩,⟨⟨(R u1 Z798 1),Z3773,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u91 Z1572 91),(R Z4146 u63 63),(R u91 Z1572 91),(R u91 Z1572 91)⟩,Z2275,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2909 u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3826,Z863,Z863⟩,⟨(R u1 Z1659 1),(R Z4166 u63 63),(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2330⟩,⟨⟨(R u71 Z311 71),(R Z3314 u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3933,Z994,Z994⟩,(R Z1820 u44 44),Z2433⟩,⟨⟨(R u91 Z519 91),Z3477,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u32 Z1181 32),Z4005,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1977 7),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3656,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4102,Z1428,Z1428⟩,(R (R Z2167 u105 105) u122 122),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3098,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3860,Z894,Z894⟩,Z1718,Z2351⟩,⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3951,Z1037,Z1037⟩,Z1841,Z2466⟩,⟨⟨Z559,Z3517,Z559,Z559⟩,⟨Z1275,Z4023,Z1275,Z1275⟩,Z2017,Z2653⟩,⟨⟨(R u71 Z717 71),Z3697,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1484 32),Z4118,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2219 u105 105) u123 123),(R u54 Z2768 54)⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3150 121) 125),Z188,Z188⟩,⟨(R u91 Z933 91),Z3896,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1748,Z2371⟩,⟨⟨Z437,Z3385,Z437,Z437⟩,⟨(R u70 Z1086 70),Z3969,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1883,(R u57 Z2496 57)⟩,⟨⟨Z599,Z3568,Z599,Z599⟩,⟨(R u91 Z1353 91),Z4041,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2054,Z2675⟩,⟨⟨Z752,Z3742,Z752,Z752⟩,⟨Z1525,Z4134,Z1525,Z1525⟩,Z2262,Z2834⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 Z3252 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3917,Z975,Z975⟩,Z1780,Z2409⟩,⟨⟨Z469,Z3433,Z469,Z469⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),(R u54 Z2560 54)⟩,⟨⟨(R u6 Z642 6),Z3618,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 Z1392 32),Z4059,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2122,Z2691⟩,⟨⟨(R u1 Z806 1),Z3782,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1584 u96 96),Z4150,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2280,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2927 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,Z3830,Z871,Z871⟩,(R u65 Z1679 65),Z2334⟩,⟨⟨Z315,Z3318,Z315,Z315⟩,⟨Z1001,(R Z3937 u63 63),Z1001,Z1001⟩,(R Z1825 u44 44),Z2439⟩,⟨⟨Z529,Z3491,Z529,Z529⟩,⟨Z1202,Z4009,Z1202,Z1202⟩,(R u71 Z1991 71),Z2639⟩,⟨⟨(R u7 Z688 7),Z3663,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1439,Z4106,Z1439,Z1439⟩,Z2188,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3864,Z898,Z898⟩,Z1724,Z2357⟩,⟨⟨(R u1 Z386 1),Z3351,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1849,Z2472⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,⟨(R Z1292 u58 58),Z4027,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2028,Z2657⟩,⟨⟨(R u71 Z726 71),Z3712,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1488,(R Z4122 u63 63),Z1488,Z1488⟩,Z2250,Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z942 91),Z3901,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1754,Z2379⟩,⟨⟨Z446,Z3408,Z446,Z446⟩,⟨(R u70 Z1100 70),Z3973,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1902 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z609,Z3582,Z609,Z609⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4045,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,Z2063,Z2679⟩,⟨⟨Z769,Z3756,Z769,Z769⟩,⟨(R Z1530 u96 96),Z4138,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2266,Z2838⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3291,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z3921,Z979,Z979⟩,Z1789,Z2413⟩,⟨⟨Z481,Z3439,Z481,Z481⟩,⟨(R u71 Z1150 71),Z3993,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1946 70),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3629,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1399 u27 27),Z4078,(R Z1399 u27 27),(R Z1399 u27 27)⟩,(R (R Z2138 u44 44) u58 58),Z2695⟩,⟨⟨Z814,Z3787,Z814,Z814⟩,⟨(R (R u32 Z1609 32) u64 64),Z4154,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,Z2289,(R u54 Z2862 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2884 u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3806,Z845,Z845⟩,⟨Z1640,Z4159,Z1640,Z1640⟩,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3298,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3926,Z984,Z984⟩,Z1798,Z2419⟩,⟨⟨Z504,Z3451,Z504,Z504⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,(R u7 Z1965 7),Z2610⟩,⟨⟨(R u70 Z664 70),Z3642,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1410 91),Z4083,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2154,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3837,Z878,Z878⟩,Z1698,Z2340⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,Z3942,Z1013,Z1013⟩,Z1830,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3503,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1225 57),(R Z4014 u63 63),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z2000 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z700 7),Z3682,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1451 u61 61),Z4111,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2195 u44 44) u59 59),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3137 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3875,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1733,Z2362⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z3962,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1863,Z2483⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,⟨Z1309,Z4032,Z1309,Z1309⟩,Z2039,Z2662⟩,⟨⟨Z735,Z3719,Z735,Z735⟩,⟨(R u32 Z1496 32),Z4127,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2255,Z2813⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 Z3239 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z3906,Z957,Z957⟩,Z1769,Z2384⟩,⟨⟨Z454,Z3420,Z454,Z454⟩,⟨(R u7 Z1120 7),(R Z3978 u63 63),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u54 (R u6 Z1915 6) 54),Z2545⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4052,Z1375,Z1375⟩,(R u57 Z2076 57),Z2684⟩,⟨⟨(R Z790 u96 96),Z3762,(R Z790 u96 96),(R Z790 u96 96)⟩,⟨(R u32 Z1537 32),Z4143,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2272,Z2844⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2906 u118 118),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3823,Z856,Z856⟩,⟨(R u1 Z1650 1),Z4163,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R u125 Z2318 125)⟩,⟨⟨(R u71 Z308 71),Z3307,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z3930,Z988,Z988⟩,Z1806,Z2427⟩,⟨⟨(R u91 Z512 91),Z3469,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1174 32),Z4002,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1973 7),Z2617⟩,⟨⟨(R u70 Z673 70),Z3652,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4087,Z1417,Z1417⟩,(R (R Z2164 u105 105) u122 122),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3095,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3854,Z886,Z886⟩,Z1710,Z2345⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3946,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1836,Z2462⟩,⟨⟨Z554,Z3512,Z554,Z554⟩,⟨(R Z1237 u27 27),Z4020,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z2005,Z2650⟩,⟨⟨(R u7 Z706 7),Z3692,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1481,Z4115,Z1481,Z1481⟩,Z2205,(R u54 Z2765 54)⟩⟩,⟨⟨⟨Z163,(R u125 (R u121 Z3144 121) 125),Z163,Z163⟩,⟨Z928,Z3879,Z928,Z928⟩,Z1744,Z2367⟩,⟨⟨Z431,Z3380,Z431,Z431⟩,⟨(R u6 Z1074 6),Z3966,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1875 u5 5),Z2487⟩,⟨⟨Z590,Z3563,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4038,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2048,Z2666⟩,⟨⟨Z746,Z3733,Z746,Z746⟩,⟨Z1512,(R Z4131 u63 63),Z1512,Z1512⟩,Z2259,(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3246,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3912,Z972,Z972⟩,Z1775,Z2393⟩,⟨⟨Z463,Z3427,Z463,Z463⟩,⟨(R u7 Z1129 7),Z3982,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),(R u54 Z2553 54)⟩,⟨⟨Z633,Z3615,Z633,Z633⟩,⟨Z1389,Z4056,Z1389,Z1389⟩,(R u57 Z2083 57),Z2688⟩,⟨⟨(R u1 Z800 1),Z3776,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u91 Z1573 91),Z4147,(R u91 Z1573 91),(R u91 Z1573 91)⟩,Z2276,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2910,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3827,Z866,Z866⟩,⟨Z1661,(R Z4167 u63 63),Z1661,Z1661⟩,Z2331⟩,⟨⟨(R u71 Z312 71),(R Z3315 u96 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3934,Z998,Z998⟩,(R Z1821 u44 44),Z2434⟩,⟨⟨Z522,Z3483,Z522,Z522⟩,⟨Z1186,Z4006,Z1186,Z1186⟩,(R u7 Z1978 7),Z2626⟩,⟨⟨(R u70 Z679 70),Z3658,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1431,Z4103,Z1431,Z1431⟩,(R (R Z2168 u105 105) u122 122),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z88,(R (R Z3099 u122 122) u123 123),Z88,Z88⟩,⟨Z895,Z3861,Z895,Z895⟩,Z1720,Z2353⟩,⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3952,Z1041,Z1041⟩,Z1846,Z2467⟩,⟨⟨Z560,Z3519,Z560,Z560⟩,⟨Z1277,Z4024,Z1277,Z1277⟩,Z2019,Z2654⟩,⟨⟨(R u71 Z720 71),Z3707,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1485 32),Z4119,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R (R Z2220 u105 105) u123 123),(R u54 Z2770 54)⟩⟩,⟨⟨⟨Z189,(R u125 Z3155 125),Z189,Z189⟩,⟨(R u91 Z935 91),Z3897,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1749,Z2372⟩,⟨⟨Z440,Z3386,Z440,Z440⟩,⟨(R u70 Z1089 70),Z3970,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3569,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1354 91),Z4042,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z2059,Z2676⟩,⟨⟨(R u32 Z755 32),Z3746,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1526,Z4135,Z1526,Z1526⟩,Z2263,Z2835⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 Z3253 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3918,Z976,Z976⟩,Z1783,Z2410⟩,⟨⟨Z472,Z3434,Z472,Z472⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3619,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1393 32),Z4060,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2124,Z2692⟩,⟨⟨(R u1 Z808 1),Z3783,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u32 Z1590 32),Z4151,(R u32 Z1590 32),(R u32 Z1590 32)⟩,Z2281,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2928 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3831,Z872,Z872⟩,(R (R Z1687 u105 105) u113 113),Z2335⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3319,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,(R Z3938 u63 63),Z1002,Z1002⟩,Z1826,Z2444⟩,⟨⟨Z532,Z3495,Z532,Z532⟩,⟨(R Z1210 u96 96),Z4010,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1993 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3665,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1440,Z4107,Z1440,Z1440⟩,(R (R Z2191 u44 44) u59 59),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z3866,Z899,Z899⟩,Z1725,Z2358⟩,⟨⟨Z391,Z3352,Z391,Z391⟩,⟨(R Z1054 u69 69),Z3958,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1850,Z2473⟩,⟨⟨Z572,Z3539,Z572,Z572⟩,⟨(R Z1293 u58 58),Z4028,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2033,Z2658⟩,⟨⟨(R u71 Z727 71),Z3713,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1491,Z4123,Z1491,Z1491⟩,Z2251,Z2807⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3187 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3902,Z947,Z947⟩,Z1758,Z2380⟩,⟨⟨Z448,Z3412,Z448,Z448⟩,⟨(R Z1105 u118 118),Z3974,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1903 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z610,Z3589,Z610,Z610⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4046,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u57 Z2067 57),Z2680⟩,⟨⟨Z772,Z3758,Z772,Z772⟩,⟨(R Z1531 u96 96),(R Z4139 u63 63),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2267,Z2839⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3292,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z980,Z3922,Z980,Z980⟩,Z1794,Z2414⟩,⟨⟨(R Z495 u27 27),Z3441,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1152 71),Z3994,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1949 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3632,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1403 91),Z4079,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R (R Z2140 u44 44) u58 58),Z2696⟩,⟨⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R u32 Z1610 32) u64 64),Z4155,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,Z2294,(R u54 Z2863 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
