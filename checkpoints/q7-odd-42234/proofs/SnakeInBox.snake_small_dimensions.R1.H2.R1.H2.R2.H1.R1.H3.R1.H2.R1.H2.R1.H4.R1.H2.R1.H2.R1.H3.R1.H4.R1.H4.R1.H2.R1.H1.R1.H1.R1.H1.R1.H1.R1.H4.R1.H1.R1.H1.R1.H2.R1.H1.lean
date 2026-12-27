import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2470951 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 69826572574799) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 3277149) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 139653278580836) (lf 139100906021045) (lf 139100906021045)) (lf 1549291054011318296)) (node (node (lf 647175) (lf 15168323762) (lf 647175) (lf 647175)) (node (lf 101716705222793) (lf 1106053) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 15101321435)) (node (node (lf 10268893331) (lf 9482770506747171569856) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 16912449543) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 130307766132963)) (node (node (lf 14832607389) (lf 3162411) (lf 14832607389) (lf 14832607389)) (node (lf 1396149973103722518) (lf 12080283700) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040845519) (lf 136904835915945))) (node (node (node (lf 873787397950718084) (lf 16040911023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3506533) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 122610379350171)) (node (node (lf 139273) (lf 1711436585126035516) (lf 139273) (lf 139273)) (node (lf 12550774955) (lf 688133) (lf 12550774955) (lf 12550774955)) (lf 55530236715075) (lf 9371954918371161129118)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 688145) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698520779) (lf 61029808365639)) (node (node (lf 10671579287) (lf 3408183) (lf 10671579287) (lf 10671579287)) (node (lf 101716973658265) (lf 131953878499386) (lf 101716973658265) (lf 101716973658265)) (lf 123709085556937) (lf 9150666052579047833768))) (node (node (node (lf 1237127) (lf 132507192107241) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 3482023) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299262110) (lf 53332555816989)) (node (node (lf 82814444134824463330082835) (lf 1720444884026638398) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 17046683653) (lf 11879686315) (lf 11879686315)) (lf 1026932878649892996) (lf 1013431976714698912)) (node (node (lf 120407194837147) (lf 3293455) (lf 120407194837147) (lf 120407194837147)) (node (lf 837768498751226002) (lf 17046683665) (lf 837768498751226002) (lf 837768498751226002)) (lf 7315628109) (lf 8781695141208057757862)) (node (node (lf 123705863938201) (lf 3547567) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584825526706189451290) (lf 123158724870216) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 14698569923) (lf 130857051963562))) (node (node (node (lf 630813) (lf 141303419314385) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 3375485) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557171361) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 141304358969537) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 13422362631) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 1892579)) (node (node (lf 4093878299) (lf 3277083) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447573) (lf 98967321215016) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 62129454227497)) (node (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 125358956118106) (lf 1548349) (lf 1548349)) (lf 14966907031) (lf 15906676941)))) (node (node (node (node (lf 548883) (lf 13503521126143398363182) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 3318163) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557138589) (lf 139653412798566) (lf 106115557138589) (lf 106115557138589)) (lf 52233044189267)) (node (node (lf 9961593105864873607174) (lf 17181909224) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 10200743941) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570617411) (lf 15101321423)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 11215841098488869093392) (lf 10200743953) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 936859236700815496) (lf 130307766132901)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (node (lf 3825639449) (lf 126455917625396) (lf 3825639449) (lf 3825639449)) (lf 62128917192783) (lf 132506789388457))) (node (node (node (lf 303109) (lf 140203773452463) (lf 303109) (lf 303109)) (node (lf 2751782947) (lf 3424615) (lf 2751782947) (lf 2751782947)) (lf 69823216705583) (lf 122610245001371)) (node (node (lf 1187977) (lf 139104127525053) (lf 1187977) (lf 1187977)) (node (lf 12550758563) (lf 15033171973) (lf 12550758563) (lf 12550758563)) (lf 55531042054213) (lf 53332690051105)) (node (node (lf 828746454143238280) (lf 3211529) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959857203) (lf 15033171985) (lf 3959857203) (lf 3959857203)) (lf 14698504387) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 13423345736) (lf 136902151184553) (lf 136902151184553)) (lf 8265082710607389065360) (lf 16040960171))) (node (node (node (lf 40134926082057) (lf 141303419363561) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 3473779) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1144019321196232862) (lf 68725718605853)) (node (node (lf 14161191059) (lf 140203773386943) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 1105937) (lf 11879686309) (lf 11879686309)) (lf 12027628456416746422278) (lf 1153045214430625952)) (node (node (lf 102815008776339) (lf 3522835) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286629) (lf 102264782405656) (lf 33538930286629) (lf 33538930286629)) (lf 15906480331) (lf 62129454243941)) (node (node (lf 8264866511433774596240) (lf 3227973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399648939) (lf 136352864600136) (lf 103916399648939) (lf 103916399648939)) (lf 5704933397) (lf 62129722662957))) (node (node (node (lf 1417361) (lf 9445818464107210014896) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 3473789) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 1135030266232520860)) (node (node (lf 86321931657363) (lf 141304224751857) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 14630469639) (lf 7449600047) (lf 7449600047)) (lf 5436416071) (lf 1859747)) (node (node (lf 4093878293) (lf 3391779) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571348) (lf 11274977320) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 66528037642313)) (node (node (lf 12013854883) (lf 3391829) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (lf 14899789974) (lf 139104396091621)))) (node (node (node (node (lf 1335429) (lf 16175194287) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 3490145) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971885) (lf 138555109113976) (lf 139100905971885) (lf 139100905971885)) (lf 52232909905947)) (node (node (lf 1302663) (lf 140754200363192) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 12080021509) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 140202833862815)) (node (node (lf 84626873552489231146975240) (lf 3227907) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 12080021521) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249731208) (lf 1062977070778040484)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 8120639513) (lf 139650057355316) (lf 8120639513) (lf 8120639513)) (lf 101553310987325458780586000) (lf 136905372803273))) (node (node (node (lf 1351813) (lf 62129856946225) (lf 1351813) (lf 1351813)) (node (lf 6912548903) (lf 3342701) (lf 6912548903) (lf 6912548903)) (lf 11732696719070832476190) (lf 999920078253867162)) (node (node (lf 1204243) (lf 1153060608667254972) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 15435874309) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 12986944728738600452128)) (node (node (lf 32437673631771) (lf 3244301) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 15435874321) (lf 417811) (lf 417811)) (lf 5167996997) (lf 131407277777123)) (node (node (lf 10625473221738958618640) (lf 3178813) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1116998273120764072) (lf 15302393956) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 6107603027) (lf 16040878251))) (node (node (node (lf 110512261243017) (lf 141303419363505) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 3408249) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744829) (lf 68725718556749)) (node (node (lf 14161240211) (lf 1153061708313116862) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 11274616839) (lf 15906218149) (lf 15906218149)) (lf 13893181639) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 119856968712216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 66528037642343)) (node (node (lf 2885984291) (lf 3211591) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 15033172052) (lf 105015911276699) (lf 105015911276699)) (lf 6241820741) (lf 68726792429613))) (node (node (node (lf 1417373) (lf 9445818463007429755056) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 3383707) (lf 101716168335497) (lf 101716168335497)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 702645114753925252) (lf 141304224686273) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040468655) (lf 15301640199) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 55531981545509)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 3825623079) (lf 126455112319016) (lf 3825623079) (lf 3825623079)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 1351717) (lf 3227993) (lf 1351717) (lf 1351717)) (node (lf 11658617006051033448476) (lf 131956428636256) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 6510256153) (lf 139104396091565)))) (node (node (node (node (lf 1597575) (lf 140203907735759) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 3375461) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 208915598770268) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 1572869) (lf 102816082665643) (lf 102816082665643)) (lf 15235342531) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3350935) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 1572881) (lf 132503030833321) (lf 132503030833321)) (lf 113813212455107) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 119859250413626) (lf 66524279021593) (lf 66524279021593)) (lf 123709085573325) (lf 9150666052579048063176))) (node (node (node (lf 188423) (lf 111225344864161882050265136) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 3375473) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 1810525)) (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 16643981317) (lf 7315267629) (lf 7315267629)) (lf 918844288368394372) (lf 123710025113761)) (node (node (lf 10404224882845128286226) (lf 3162383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 16643981329) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 106113677910169) (lf 3211583) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064487963) (lf 16913006716) (lf 33539064487963) (lf 33539064487963)) (lf 6107586579) (lf 130857723248810))) (node (node (node (lf 237585) (lf 132507057856689) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 3506553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 46730922074131) (lf 141304359002337) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 12482723847) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 981886983952621714) (lf 3424537) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101716973740197) (lf 131951596797976) (lf 101716973740197) (lf 101716973740197)) (lf 1695823) (lf 66527500754985)) (node (node (lf 3422871587) (lf 3162443) (lf 3422871587) (lf 3422871587)) (node (lf 855787295844221082) (lf 16643981396) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544200348022960848916) (lf 16980517101))) (node (node (node (lf 253969) (lf 203416228479026) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 3506559) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 1677910035) (lf 141303956119745) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 16107044871) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 13134568226422340206628)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (node (lf 4228177943) (lf 139649252048936) (lf 4228177943) (lf 4228177943)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 55528894275619) (lf 3391835) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187741) (lf 126459138850916) (lf 106115557187741) (lf 106115557187741)) (lf 8120967241) (lf 1957999))))) (node (node (node (node (node (lf 286727) (lf 69826572574767) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 3162463) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 131956831289446) (lf 139100906021037) (lf 139100906021037)) (lf 1549304248150851608)) (node (node (lf 385055) (lf 2039929) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 1187845) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 10671562903) (lf 9482770506746634698944) (lf 10671562903) (lf 10671562903)) (node (lf 62125695688749) (lf 16912539772) (lf 62125695688749) (lf 62125695688749)) (lf 128106595131529) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 3195179) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149972701069334) (lf 119858847760436) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 8781650092566125297862) (lf 128108608430249))) (node (node (node (lf 1089541) (lf 17114718415) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3539301) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341807) (lf 121510733439179)) (node (node (lf 270353) (lf 141304224653533) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 1089620) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 1843297)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 1187924) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416439491) (lf 61029808365607)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280873) (lf 136351925076026) (lf 136901614280873) (lf 136901614280873)) (lf 132505178579145) (lf 9150666052578913616040))) (node (node (node (lf 1368199) (lf 141303419363565) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 3359091) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019871287689390) (lf 51133398294605)) (node (node (lf 10134659219) (lf 1720444884026638398) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 17046741118) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 1153045214564941984)) (node (node (lf 102814874558611) (lf 3326223) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 17046839422) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 1044962122311188646)) (node (node (lf 123708011454621) (lf 3391811) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834533905444192282) (lf 125357748158536) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14698569875) (lf 1941613))) (node (node (node (lf 630829) (lf 141303419314353) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 3391869) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 141304358904033) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 13422878792) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 15504007363)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 102265856147496) (lf 103915996881045) (lf 103915996881045)) (lf 5302214727) (lf 66527500738633)) (node (node (lf 12013838499) (lf 3211601) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 126458467762266) (lf 33539064504365) (lf 33539064504365)) (lf 14899888326) (lf 15906676909)))) (node (node (node (node (lf 548899) (lf 16175194343) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3342687) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472885) (lf 136355548954736) (lf 139101174472885) (lf 139101174472885)) (lf 52233044189259)) (node (node (lf 1302673) (lf 140754200363192) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 10201636888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644392003) (lf 17114603743)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124826914795126800) (lf 10201735192) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (node (lf 8120639541) (lf 131953475846196) (lf 8120639541) (lf 8120639541)) (lf 62127843418185) (lf 136904835899593))) (node (node (node (lf 565253) (lf 9372026984762097385646) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 3457383) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 120410684874907)) (node (node (lf 1319057) (lf 140754468831452) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 15033475168) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 6510338129)) (node (node (lf 828750302635278472) (lf 3227913) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187619) (lf 15033573472) (lf 3557187619) (lf 3557187619)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 1572948) (lf 136902151184537) (lf 136902151184537)) (lf 8855378520966094717072) (lf 15906660523))) (node (node (node (lf 79790579942186610048679940) (lf 132507192074449) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 3539315) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421881) (lf 68725987057749)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 1187975) (lf 12685025453) (lf 12685025453)) (lf 12027736546106405347334) (lf 1859683)) (node (node (lf 120407194820755) (lf 3178773) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286613) (lf 12886147096) (lf 33538930286613) (lf 33538930286613)) (lf 14027432133) (lf 66527500755045)) (node (node (lf 8265006124671624773776) (lf 3293509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399648923) (lf 138551887888456) (lf 103916399648923) (lf 103916399648923)) (lf 51132995625029) (lf 68727060930637))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 3506557) (lf 101716705222823) (lf 101716705222823)) (lf 106115288670369) (lf 1135028616763637916)) (node (node (lf 99516071190675) (lf 141304224751841) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 14630838362) (lf 11879702699) (lf 11879702699)) (lf 44535120453641) (lf 1876069)) (node (node (lf 6241361941) (lf 3178789) (lf 6241361941) (lf 6241361941)) (node (lf 828761849185206420) (lf 119858042454056) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731143) (lf 66528037642281)) (node (node (lf 12013887651) (lf 3424597) (lf 12013887651) (lf 12013887651)) (node (lf 68723570860061) (lf 139652607492186) (lf 68723570860061) (lf 68723570860061)) (lf 122059885166742) (lf 132507057823949)))) (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3514795) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971869) (lf 139654620758136) (lf 139100905971869) (lf 139100905971869)) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 140754200363192) (lf 1433735) (lf 1433735)) (node (lf 1342097980676988962) (lf 12080685108) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14161584323) (lf 14967070927)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 12080783412) (lf 132503030849705) (lf 132503030849705)) (lf 1663051) (lf 8707908163813707907236)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 12886425658) (lf 31339638497305) (lf 31339638497305)) (lf 101553901283135817486237712) (lf 136905372803241))) (node (node (node (lf 1613957) (lf 62129722695761) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 3285391) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405487) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 139104060407996) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 15436128358) (lf 7315234859) (lf 7315234859)) (lf 125907571876035) (lf 123710025212113)) (node (node (lf 50031738724379) (lf 3260685) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 15436226662) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 128108608643271)) (node (node (lf 10625756950164884652048) (lf 3195197) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1116998273120665752) (lf 15436611686) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5704933443) (lf 16040681643))) (node (node (node (lf 6198790635083801870468) (lf 132507191877809) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 3424633) (lf 57727112241189) (lf 57727112241189)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 7748434236364146507923) (lf 140203706269886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906349229) (lf 11275395112) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3211543) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 123155503644696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480325) (lf 62129454243913)) (node (node (lf 3422855203) (lf 3227975) (lf 3422855203) (lf 3422855203)) (node (lf 105015911211163) (lf 15301640276) (lf 105015911211163) (lf 105015911211163)) (lf 6241820693) (lf 13429734148748914294828))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3408255) (lf 128105521160359) (lf 128105521160359)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 810733704834072708) (lf 141304224555201) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11745452199) (lf 15301927012) (lf 11745452199) (lf 11745452199)) (lf 99135754491495030974873608) (lf 59930430971973)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 4228325415) (lf 131952670539816) (lf 4228325415) (lf 4228325415)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 29139809902627) (lf 3277145) (lf 29139809902627) (lf 29139809902627)) (node (lf 11658900734477227884572) (lf 136354475212896) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 8120868937) (lf 139104127590605)))) (node (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 3391845) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 208915598770236) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 1572997) (lf 11745468587) (lf 11745468587)) (lf 14161633475) (lf 140202699612319)) (node (node (lf 101715631349911) (lf 3416479) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607917) (lf 1573009) (lf 132504104607917) (lf 132504104607917)) (lf 13893214411) (lf 1892455)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703145) (lf 123157785346106) (lf 106115288703145) (lf 106115288703145)) (lf 123709085573321) (lf 9150666052579048063144))) (node (node (node (lf 319495) (lf 13577312605488510795824) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 3408241) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 53332555817045)) (node (node (lf 5570224147) (lf 210015244632158) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 16644087928) (lf 4094009381) (lf 4094009381)) (lf 8412634141899923931268) (lf 141302345490593)) (node (node (lf 10404368998033204142098) (lf 3211535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 16644186232) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 3277119) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455804051498) (lf 17047224446) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1794259) (lf 1071986468854513834))) (node (node (node (lf 368657) (lf 141303419347153) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 3539321) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197744817) (lf 123709890977949)) (node (node (lf 46731190509587) (lf 141304359002305) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 12483354682) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 1876195)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 103915996995749) (lf 136349643374616) (lf 103915996995749) (lf 103915996995749)) (lf 5436465227) (lf 57731273269289)) (node (node (lf 6644129827) (lf 3195211) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844155546) (lf 16912449620) (lf 855787295844155546) (lf 855787295844155546)) (lf 14967005383) (lf 16175177933))) (node (node (node (lf 385041) (lf 1859795) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 3539327) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933327044768) (lf 69825364451407)) (node (node (lf 2080579607) (lf 141303419248833) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 16107233392) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 13134550210374361710628)) (node (node (lf 14832378013) (lf 3424553) (lf 14832378013) (lf 14832378013)) (node (lf 1396149973103820838) (lf 102266661453876) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040714443) (lf 132506789404873)) (node (node (lf 29140078370853) (lf 3440987) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472891) (lf 131956697071716) (lf 139101174472891) (lf 139101174472891)) (lf 6510157849) (lf 69826572574823))))) (node (node (node (node (node (lf 548871) (lf 69826438291535) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 3211615) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 136354877866086) (lf 139100906021021) (lf 139100906021021)) (lf 1549304248956157976)) (node (node (lf 647199) (lf 206716307046456) (lf 647199) (lf 647199)) (node (lf 128104984289417) (lf 1089553) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 140202833862875)) (node (node (lf 10671546515) (lf 9482770504547611443392) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688745) (lf 17046683655) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035209) (lf 128108474425509)) (node (node (lf 1302559) (lf 3244331) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 136905372803301))) (node (node (node (lf 73733) (lf 17114718383) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 3359079) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341791) (lf 121510733373595)) (node (node (lf 401425) (lf 141304224653501) (lf 401425) (lf 401425)) (node (lf 11745452195) (lf 14630469637) (lf 11745452195) (lf 11745452195)) (lf 55531042021443) (lf 6510338141)) (node (node (lf 720660063086346376) (lf 3383707) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466419) (lf 14630469649) (lf 1466419) (lf 1466419)) (lf 13893198019) (lf 56631493189671)) (node (node (lf 14966579355) (lf 3473719) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 138550948364346) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353741) (lf 16040960227))) (node (node (node (lf 1630343) (lf 132507192107217) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 3391859) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019871287689374) (lf 68725718605909)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 139271) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 9445746397716005126304)) (node (node (lf 120407060603027) (lf 3473683) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 92369177608216) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 1071983720075411622)) (node (node (lf 123708011454617) (lf 3178821) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559979) (lf 126457259802696) (lf 105016045559979) (lf 105016045559979)) (lf 6241820755) (lf 68727060930661))) (node (node (node (lf 9887797121271134814212) (lf 132506789224625) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 3416479) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 1135030266232520908)) (node (node (lf 83417800140907063963435012) (lf 141304358904001) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 688135) (lf 4228243495) (lf 4228243495)) (lf 4899528773) (lf 15504007331)) (node (node (lf 4093911069) (lf 3211553) (lf 4093911069) (lf 4093911069)) (node (lf 6936804533563976614036) (lf 12886278184) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6375989323) (lf 66527500738601)) (node (node (lf 15235063971) (lf 3342673) (lf 15235063971) (lf 15235063971)) (node (lf 33539064504349) (lf 131956025983066) (lf 33539064504349) (lf 33539064504349)) (lf 14899888278) (lf 16980484301)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114734831) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3375457) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472877) (lf 138554572243056) (lf 139101174472877) (lf 139101174472877)) (lf 52233044189211)) (node (node (lf 1433745) (lf 17181909176) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 11274616837) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 15101321375)) (node (node (lf 1677910037) (lf 3195139) (lf 1677910037) (lf 1677910037)) (node (lf 11216124826914660876304) (lf 11274616849) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1044945627757707400) (lf 130307497435301)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 3825541145) (lf 136351522422836) (lf 3825541145) (lf 3825541145)) (lf 62128917192781) (lf 136904835899561))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 3539303) (lf 3154452519) (lf 3154452519)) (lf 8523341871) (lf 999920078253867210)) (node (node (lf 1450129) (lf 140754468831420) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 15301640197) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 6510338081)) (node (node (lf 828750302635262088) (lf 3178765) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187603) (lf 15301640209) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 14631305306) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609906966672) (lf 15906463915))) (node (node (node (lf 79791760533807327459983364) (lf 132507192074417) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 3252619) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 68725987057741)) (node (node (lf 12013723795) (lf 140754603065534) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 10200743943) (lf 15906250925) (lf 15906250925)) (lf 13490512067) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3195157) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 109961363914776) (lf 31339638464533) (lf 31339638464533)) (lf 14832771277) (lf 57731273498697)) (node (node (lf 1335331) (lf 3342661) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 139651399532616) (lf 103916399583387) (lf 103916399583387)) (lf 51132995624981) (lf 68727060930605))) (node (node (node (lf 1286277) (lf 9445818464107209818288) (lf 1286277) (lf 1286277)) (node (lf 97318121824393) (lf 3539325) (lf 97318121824393) (lf 97318121824393)) (lf 141300197695665) (lf 1135030266232406172)) (node (node (lf 99516339626131) (lf 141304224751809) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 15033171975) (lf 11879702695) (lf 11879702695)) (lf 4899528713) (lf 59930162520133)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 846776247694688404) (lf 123156577386536) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449862223) (lf 62129453998121)) (node (node (lf 15235113123) (lf 3490133) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810925) (lf 125359358771296) (lf 68723570810925) (lf 68723570810925)) (lf 6510256201) (lf 132507057823917)))) (node (node (node (node (lf 1204359) (lf 132507192058063) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3195235) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084401006900703232156) (lf 139654889193596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 2072701) (lf 1695879) (lf 1695879)) (node (lf 1342104577880981547) (lf 12482723845) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15235326147) (lf 17114587355)) (node (node (lf 84122774184073) (lf 3293443) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 12482723857) (lf 132504104607919) (lf 132504104607919)) (lf 1486230763086635074) (lf 1044961022799544484)) (node (node (lf 6375596055) (lf 3391797) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 109963645616186) (lf 66524279119913) (lf 66524279119913)) (lf 101553901350691461298487312) (lf 132506789159081))) (node (node (node (lf 1105927) (lf 13577312605488510992464) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 3309935) (lf 6912532515) (lf 6912532515)) (lf 106115691405471) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 16107044869) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 50031738740763) (lf 3293453) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 16107044881) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 131407277777095)) (node (node (lf 106113677910173) (lf 3277117) (lf 106113677910173) (lf 106113677910173)) (node (lf 1531963) (lf 16107700336) (lf 1531963) (lf 1531963)) (lf 5704933395) (lf 15235375275))) (node (node (node (lf 7379382255801213173892) (lf 141303419347177) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 3449251) (lf 31339370061863) (lf 31339370061863)) (lf 106115691389089) (lf 105180088500219139439820828)) (node (node (lf 1220629) (lf 141304359002361) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 12080021511) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503794375) (lf 6913024035)) (node (node (lf 981886983952629915) (lf 3227927) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464594523139899412) (lf 125354526933016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906611405) (lf 62129454243881)) (node (node (lf 6644080675) (lf 3342663) (lf 6644080675) (lf 6644080675)) (node (lf 102816351084699) (lf 15435874388) (lf 102816351084699) (lf 102816351084699)) (lf 5704818709) (lf 13429788193594314162220))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 3441023) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 810733705035423876) (lf 141303956250849) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819226795) (lf 15435874311) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 57731139018789)) (node (node (lf 14832345243) (lf 3309863) (lf 14832345243) (lf 14832345243)) (node (lf 4228325399) (lf 136350717116456) (lf 4228325399) (lf 4228325399)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 55528088969251) (lf 3342681) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187765) (lf 138553498501216) (lf 106115557187765) (lf 106115557187765)) (lf 5704851481) (lf 139104127590573)))) (node (node (node (node (lf 1597587) (lf 17114718439) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3424613) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 122610379350227)) (node (node (lf 927837191354318982) (lf 208915598639164) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 13422362629) (lf 102815948431523) (lf 102815948431523)) (lf 8338874188302428700867) (lf 17114587343)) (node (node (lf 101715094462601) (lf 3449251) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607913) (lf 13422362641) (lf 132504104607913) (lf 132504104607913)) (lf 120410282221763) (lf 61029942616163)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 125356808634426) (lf 106115288703129) (lf 106115288703129)) (lf 132505178595529) (lf 8855486620552901755048))) (node (node (node (lf 581639) (lf 13577312605488242360368) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 3441009) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 53332555817037)) (node (node (lf 3422773267) (lf 210015244632126) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 16912449541) (lf 7315234853) (lf 7315234853)) (lf 1026930679425286276) (lf 123709890896033)) (node (node (lf 87421711769747) (lf 3244303) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 16912449553) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 1071984270166999238)) (node (node (lf 123708011454623) (lf 3309887) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834534455804051482) (lf 13422461000) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1728707) (lf 130857723052202))) (node (node (node (lf 630801) (lf 141303419347121) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 3187075) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 141304358969585) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 1572871) (lf 7449485359) (lf 7449485359)) (lf 15503843527) (lf 15369789635)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 103915996995733) (lf 138548666662936) (lf 103915996995733) (lf 103915996995733)) (lf 5436465223) (lf 66528037642341)) (node (node (lf 87650737709102135901454371) (lf 3244363) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 846779546229620890) (lf 17046683732) (lf 846779546229620890) (lf 846779546229620890)) (lf 14967005335) (lf 16175177901))) (node (node (node (lf 647185) (lf 1859763) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 1105925) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 10256524826167014998022) (lf 9482770506747171700960) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040583343) (lf 16643981319) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 13134568224772871192612)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820822) (lf 12886376500) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14966972615) (lf 132506789404841)) (node (node (lf 55528357437477) (lf 3490139) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665325) (lf 136354743648356) (lf 103916399665325) (lf 103916399665325)) (lf 8120967193) (lf 62129856897103))))) (node (node (node (node (node (lf 286739) (lf 69826438291503) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 3277151) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 138553901154406) (lf 106115557138605) (lf 106115557138605)) (lf 1794139)) (node (node (lf 647215) (lf 141303956185273) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 1187973) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 711652314142883974) (lf 9482761497348356702400) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695672361) (lf 17046757502) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249747652) (lf 130307766132933)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (node (lf 3825639465) (lf 125356405981236) (lf 3825639465) (lf 3825639465)) (lf 62127843434569) (lf 132506789388489))) (node (node (node (lf 172037) (lf 140203773452495) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3408231) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 122610245066955)) (node (node (lf 663569) (lf 141304224522429) (lf 663569) (lf 663569)) (node (lf 12550791339) (lf 14630821978) (lf 12550791339) (lf 12550791339)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 828750302635278484) (lf 3178761) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 434227) (lf 14630920282) (lf 434227) (lf 434227)) (lf 14698537163) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3522871) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 139650460008506) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353737) (lf 16040960203))) (node (node (node (lf 1122313) (lf 132507192107185) (lf 1122313) (lf 1122313)) (node (lf 1035920284480454790) (lf 3424627) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1144019871287591070) (lf 68725718605901)) (node (node (lf 12013707411) (lf 141304358756543) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 1187847) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 1153045214564843680)) (node (node (lf 120409073885339) (lf 3490067) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 98966247473176) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 1908841)) (node (node (lf 7084274890716363292816) (lf 3195205) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559963) (lf 131954818023496) (lf 105016045559963) (lf 105016045559963)) (lf 5704933445) (lf 62129722662989))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 3441021) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 1008927827197264028)) (node (node (lf 83418980732527781374738436) (lf 141304358772929) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 1106004) (lf 7449468967) (lf 7449468967)) (lf 40136939708425) (lf 1859779)) (node (node (lf 6241394717) (lf 3277089) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163571364) (lf 109962437656616) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731147) (lf 57731139051561)) (node (node (lf 11476983971) (lf 3375445) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (lf 14094483606) (lf 16980484269)))) (node (node (node (node (lf 1204357) (lf 16175194319) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3408225) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472861) (lf 139654083887216) (lf 139101174472861) (lf 139101174472861)) (lf 51133398278171)) (node (node (lf 1695889) (lf 16712007864) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 11275378728) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 140202833862863)) (node (node (lf 3825410071) (lf 3219847) (lf 3825410071) (lf 3825410071)) (node (lf 106114751783085) (lf 11275477032) (lf 106114751783085) (lf 106114751783085)) (lf 1044949476249747592) (lf 1062977070778040516)) (node (node (lf 4228112411) (lf 3244337) (lf 4228112411) (lf 4228112411)) (node (lf 8120639529) (lf 138550545711156) (lf 8120639529) (lf 8120639529)) (lf 62128917192777) (lf 128108474212521))) (node (node (node (lf 1220741) (lf 62129856946281) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3309933) (lf 56628003282983) (lf 56628003282983)) (lf 8523341855) (lf 8191345281055680184474)) (node (node (lf 1712273) (lf 140754468700348) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 15301910628) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 6510321697)) (node (node (lf 1269787) (lf 3195149) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 15302008932) (lf 483379) (lf 483379)) (lf 5436448843) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3522875) (lf 1318945) (lf 1318945)) (node (lf 864792845361676440) (lf 15033958496) (lf 864792845361676440) (lf 864792845361676440)) (lf 1728595) (lf 16040878283))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363537) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 3375481) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 68725987057693)) (node (node (lf 12013756563) (lf 140754602934462) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 10201653272) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 6778806339)) (node (node (lf 120409073868947) (lf 3227925) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 10201235480) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906513101) (lf 57731273498665)) (node (node (lf 2617548835) (lf 3162439) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 14630469716) (lf 105015911276715) (lf 105015911276715)) (lf 46734814781461) (lf 68726792429645))) (node (node (node (lf 1679493) (lf 9445818464106941382832) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 3359103) (lf 128104984289447) (lf 128104984289447)) (lf 141300197695649) (lf 1826911)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 15033491552) (lf 12819243183) (lf 12819243183)) (lf 5436416069) (lf 59930162520101)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 125355600674856) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 66527500509225)) (node (node (lf 8338730055520019054755) (lf 3178841) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810909) (lf 126458870415456) (lf 68723570810909) (lf 68723570810909)) (lf 8120967253) (lf 139104396091597)))) (node (node (node (node (lf 1335431) (lf 132507192058031) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 3309923) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 12483338298) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 14967070879)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 12483436602) (lf 106114751766697) (lf 106114751766697)) (lf 1486237360290627659) (lf 1062975421309026468)) (node (node (lf 6375858207) (lf 3424565) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119897) (lf 12482936890) (lf 66524279119897) (lf 66524279119897)) (lf 114912858317001) (lf 136904835670185))) (node (node (node (lf 73735) (lf 13577312605488510992432) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 3342703) (lf 6912598055) (lf 6912598055)) (lf 140200686117051) (lf 999919527894007962)) (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 16107217008) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 141302345490641)) (node (node (lf 50031738707987) (lf 3326221) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 16107315312) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 3309885) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638710399003) (lf 16644571256) (lf 34638710399003) (lf 34638710399003)) (lf 6107586627) (lf 130857723248842))) (node (node (node (lf 7379454313395251101828) (lf 132507057856721) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 3473785) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 29138736029715) (lf 141304359002353) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 12080701492) (lf 1433647) (lf 1433647)) (lf 13893165251) (lf 13060754226330580041762)) (node (node (lf 981886983818403986) (lf 3277079) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608667668) (lf 126454038577176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8707854109071898132676) (lf 66527500755017)) (node (node (lf 2886000675) (lf 3424585) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844221098) (lf 16107044948) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995510293) (lf 16175177957))) (node (node (node (lf 918828892453732484) (lf 679987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 3473791) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 1237015) (lf 141303956250817) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 15436144742) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 13134568226422340206660)) (node (node (lf 10805813397) (lf 3375401) (lf 10805813397) (lf 10805813397)) (node (lf 4228276263) (lf 138549740404776) (lf 4228276263) (lf 4228276263)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 55528357404707) (lf 3359067) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557187757) (lf 139653010145376) (lf 106115557187757) (lf 106115557187757)) (lf 8120868889) (lf 9298240007367613317292)))) (node (node (node (node (lf 1597603) (lf 16040911055) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3457381) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 122610379350219)) (node (node (lf 1187857) (lf 1711436585126035516) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 13422862408) (lf 11611234467) (lf 11611234467)) (lf 1613893) (lf 17114587295)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 13422960712) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980291) (lf 61029942616103)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 126456320278586) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353743) (lf 9150634525732254580904))) (node (node (node (lf 1122439) (lf 13577312604388730732592) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3457393) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 5570256915) (lf 210015244501054) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 16912523388) (lf 7315365933) (lf 7315365933)) (lf 1026932878448541828) (lf 1153045214564942032)) (node (node (lf 102815008792731) (lf 3260687) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 16912621692) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 1071984270166999206)) (node (node (lf 106113677893785) (lf 3350935) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455803985946) (lf 119860189937736) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1728659) (lf 129757540335786))) (node (node (node (lf 368669) (lf 132507057660081) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 3219847) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171377) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 141304358969569) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 1572999) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 15369789603)) (node (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (node (lf 99517816152213) (lf 139648178307096) (lf 99517816152213) (lf 99517816152213)) (lf 6376005711) (lf 62129454227529)) (node (node (lf 11208532131) (lf 3342667) (lf 11208532131) (lf 11208532131)) (node (lf 855786745484361882) (lf 123159932829786) (lf 855786745484361882) (lf 855786745484361882)) (lf 14161600663) (lf 16980484325))) (node (node (node (lf 253959) (lf 1728691) (lf 253959) (lf 253959)) (node (lf 128104447385737) (lf 1089543) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 12913153249393756454942)) (node (node (lf 87421443301523) (lf 9482770506747171700928) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 16644104312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 13134568226422339960868)) (node (node (lf 14832345237) (lf 3522857) (lf 14832345237) (lf 14832345237)) (node (lf 1396146674166186006) (lf 109963242962996) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040714439) (lf 136904835915977)) (node (node (lf 55528894308389) (lf 3195229) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399665309) (lf 138553766936676) (lf 103916399665309) (lf 103916399665309)) (lf 8120770585) (lf 62129856897071))))))
set_option maxRecDepth 524288 in
private def p2470951 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc6204ddf874a22326b8c6e10e79287e55c8d71143e37761c2888c9bb7363c44c4dd9870a223a6c7ccff14c1287e55c8d71070a223c54c88f7156a238456088f915520dd450f8d8f1539287e3bf8d7b143e2ac26bdc7470f161dfc6e84d71957235c40878a891af622326eac80d194535c655c8dd501ee223c5508d71153a17b455488f91531375e5388a189bab043c5448d7b87562a626b8cd711af5374e65e8a189b1f17b45504d7b8e8e1e2c3bf8d7b1b1d37466e88ab0943f1fec50f88bd123e29da6bdcab11af62ab26e8ccef155926ee49f8a33137526ce52f89b29b9f1f644554dcd8db622026e5c2190f12372636d8dc78fae1c422b0c55f0ac137161cd8d1c9247248c52d4a0394ba280a6e1c2a91b8330944404dbf866e0fd41b3494387360c742394919811224644a14dbd87ce0ef26ddc87d0f7135d62dd8d749b47123c26f4d89864e0d4a6c1c401116535ee6d18cee9adb053c1ef410f821e36226adc7eb00ed338e20588ae92ff248c4bf410f821e2a646bd8d8d15220c9c6b683791ab625e448d899519c535b607b810f1af635b46c14d7b9af62a826dcc805117525ee52a897a9b6f077c6124db59b5a2272677c02b005233ba6d9c7ef10e136c63f588709b5f1fbc6c24dad9856265a6d5c7fb1b531b343934da78d9a1caa6d2c6cd0ff61d243944da39b0e25e26d0c69d104e232a6cfc4d50e79367645d8cff141934464668d11119d366e2ad85149b330be404e4d978f0a22226cac7791111364e26187268ac3158445d4d9193620fca6adc029004a364454e85fb155234cc44687470752356a6c8c8891b1f00a401287470f2e356a6c6c39f1119362e53289949aeb1a042f24ce38052009c671888c9adb35b46ba8ab89b1335b455c4d8794ca286a6c2c7f100ed360e0148025111a22241cf83a90e8e2a44546832704ba0dec6c0cc4712ed35fe1d4888e9af717dc2f88d7a9afb30843fd8d029af72aa447c8ab89af31e444444d7789aa17a26bac8891ae22a742fa8aa09ae3089c6648d709ae72474529495b94ba256a6b8cab10f2e08c45464d6f8f2e34226b6c5f7154135ae45f856d117935a619b83d89acf022409d893b12bb297c4ae4d65919a233c34f8c609ac71f143a48cb69ac314a431a4d5f863a11ea6aec40107b1356e12e8a8c9ab31a3c6aa4d5784321e3c3884d559046232a6a9ca57191a1ca26a8c99904ba353e48f897c9a9b21e44c98a711485352e3498d498a4e18da6a3c6810c6135163fa80769a871e046a0c3a9111534fe33788ba9a7b204c4664d3b98c2234a69cc89d1a6f294469aca6514c534ce47c88889a631a342f24d2f873e222a696c8dd111134ae62389929a5310dc61e4d279236289a692c673117d348e33785e49a431a2c2f24ced99da25f268fc6970bd5347618e847c9a371fe439f4d19901a232a68bc5290c6d3456491899c9a271a3404e4d118d3e206c04e4d0f881a01da4f6ca5114ca26541a94921924227b2686c8ed1119342e53289e89a130e8c4474d0799022662682c39b04320a22681c8bd1a03293c67fca7114dd33f63e28aac99f732f45274cf9907a33de5298a55147933d634a85ea99e718fc44e4cf1898e1c9a677c6cd0df533b65208a5692e729344b94ceb90161cfa66cc75919b22ac2674c3bb135324944d44ce786523396014802706a5338e1cf8353152133863b9888899bf1f7c4564cdd873e23dc4454cdb8d1a1b1a66cc7470eca1dbc5568a9d0db2335e26a874299ab24f44e9ca4d13a5334e044893b121e260c1494cd191ce1a2c3634ccf992626524c3c40b08f9244e4b08913130e0a4a666c8f51111332e20588ac999313543bf874310f6179a663c961198b28cc4c34cc386520f9c1a74cc1864e0e1c11883530e5632fe4c98cbd94e2289265dc55100ed32e625486fa996f1b3437c4cb591be2232659c7cb0f9a019264fc547193d32c638a87110aa61fb403b4caf8e2a1c442a984b8994b15fc6524cad85521f02655c23d0f021d0a654c8150139329e40587c0994b0bf404e4ca391ba232a650c5490c69327e2a488aa993b21fc1e58630993710fc21e809c9933206464bc8d71195325650d8c9394ca2942648cb5301c22e12647c9a5191b29045154c8b83e21c5a644c43f0d3e234a643c0d506a532160a78630990710d41ec4c81923e287a63fc23106f531f62aa87b698f71b844404c79901a233263bc90d001931d634e809c98e71e5c4444c718e2e1c3c3c6821c98df1d1c4444c6d8b8617040104c6b8cba01da634c4051881319e19e833f004131963dc87c105a6152403b4c63899a179a630c8251046027262fc93b18bb019462dc90f125d316648580dd18af24240064c558dce14a43df4c538f82314637386e90041313e0068065121229744964c4d94ba2422625c37b1893293c623ca71133d31163ae86f8988724e452e89e098831f9c3f28076987f149c34c862c987b0cdc1fa83d89877109c45e4c3989aa178a61bc4a9178130d6291849c986708d411b8c31801a02244868a5f127530be49d8088985b2264615c91d14cd30a624a84910f6d309e287850d0a9616b2612c5bd0b7e0082611c23d0e8530863a88884983f1d744424c1d97121d445c54c1b97aa1d445eb4c1987162df260bcc1717fa30143a48c0a982f305c5fc875117f5305e3a5875d1805) (ReplayFast.packedGroup 6 0x3aa67388b1e9d4f363c44e4ea59132363c45d4ea3985a2212750c76911093a7e69a8a0e995b1ba46564e9d8f8622b2747c421119939662618e589cd307fc65b4dd79bae267a732c49f0a1124760358067123a1a2c34a8666923b39a45918e65165624747478b369d3707fc37d4e8f9d1e17bc59d8e998f223a32747c7d9015e02b443888e91d1d24767348e65123a2caa127c24f106d3a5e3708b32923b2d0c591866f12393a563b9882a9d271f0c37b4e9189aa2cca66ac4c919aa022248ec91d1d1f17bc59d491d923a2ccc7388e8d8bda2c7a738c0af0152249626a877f0a1d24763fd88bb14ea247451485ed163e24942f78b3b1ce2223a492c5ed124a2c7a743c5f1161524961c287fb117629d448e8a2914de24945278c21167639c444488ed163539e607083529ce31d1c3c58797165e2c3c3668e6f84621ca2732cb4316461ad43408b270b62399459d888d111239e47388b131cde3a1c58783ad0f2e39fc5854e8796662cbc366874703fe3a1c59b8791163e32e4745ca191d132494521832710f13a1e5998b2f0d9a1d1c3fd83271a4f08c443c87291a4e2912737c78b1cdd3a161bd8e8394ea3a0652a89a29cff17d458f4e7d94ea39ee52a8a289cf32234444877f1cdf39bc58f4e7783fe0d3c6838cb89ce3363458d4e6f96360eac2fa8b0a9ccb2d0c7388b1316360e2c1938e77149e24945378681164e1ad47348b230cde18e405680ab1cde22a473284789cef2c8c7388b1316360e2c2fb8b0b0be62c7c44280af01521d1c28784d50bc22ccc5448759161d39be2d8866f1cee29c47374e7793ee290c537861310f222ec28986cb0ff21eda73ac6e10f6d39c63408b2716461ad47348639168616c47384e738fb222b2738ce710cde02b40558e6f124a29bc45f8b1b0842102c23c4e6f9cde39aa738c0ad01560e144c38b1a9cdf293c4f380af015602a444287470be62c7c28785110bc2127c0928e6d81aa1762735c5f7161539a603580670cda1a043354e678db22202732c421117d398e1f0889c9cc303440a94e5f8802110272ec0af015a203472dc7d910d939663fc87269a5734ac1be4e578b86054272ac3a31115394e64a86f89ca319644574e4f91ae22b2726c8d7115530ae6158a1c9c97163c41a4e498b1e20fa723c421084e11e41fd8b169c8b129c37b4e4384621caa720c5b30b6a313a624cc4906f938fe1f08366921b297c4864c7789aa142a487c90f094a31da62fcc5f011138f6193837c9c77037c1a84e39925a0192616cc2d14a538de21b84789c6b12a437b4c5788420f5a485c90b18ad38ce07083509a9716ec6a54a35811220244a08a09146938c6323864900c938be68386f89c5b29744ec44198922151425f4417883201c420b4e2b8d9a202c6024e29913a2984713c92514de30ea6d8c5a51b61389606681069a1f103c6874e238a9e152c3874e2184821d0a70fc5bb0cd5387640b82410e7d386e26a8bc89c2f385c33087f31155385e6a28e169c33070c33186c29c2f22ac45686631a1d385664f852a9c27232c467843b1949336626e8cd89c23154425c4e0f803e136c39e8743102e090a706c551097d37ee6fd8e0d16ce1d845e14e0d8eda1d7c5b74e0b902e21ba704c041008a17aa6fdcdfb17f538066fe87f30fea3802703cab3155e381636c87149c0737f43f887ef1c0331ac03b8dff881e22ba6fec8ab115a10346354dfb978e1d9c5b94df79bee2f143b38b709bef1d343a78b669bdf19cc5f34d138336069c23c4c6b8cbe31aa649c8190b3a21ba544c3a713d30714095497d88160da248fc4d30e790de650f8df71bde2a3450f838f1a262a646f78a8d1926287c0878a8901ee00ac0148027004a2a842f78aa91aea071455288850b62293c5288a57124a246c48f8a6f13d225f42ec825d0c721b0c337868b15820de445f4df990161cf2654c8171951344e6f78a8d143e03dc5418a7d0e8e1d943b5875915422ab455a8ab10bde1b6426a8aa90e7a17a440b88151a2534760e28d1c9bef37dc54e4923933a248c4424def9bde2a7450f8df78be62a826c2c17b0aaa36126f9c4b30e2937be0878a8900a2287c07b8def02562a8454c81c51be537d617d828c9be717bc5544db784760a2a649cc93143e36dc1c78a8c9be31a246f5c4d10bd136de50f8aa10be62a742f78aa919260e140878a8901ee014409581c51531336640a873c9927287c66c8a91021e2a2407b8023154217bc2f98aa9153a35d45528deb1be237cc0288a8d19261dac55a88ef1b6d37ce095812902ee1aec07985bf0bc937c666c8a911bde37cc649ca1f1be2324c4424df3951a287c441876b156a23ec1d84df18052009c4ca8d889bdf043c54483a7153137b6113874499b333645508a1f01ee17bc5548d75154a37ae2d887470056009c4428a51123627a42ec86451bd537a635d812a9bcb0b3c03b4cd99bca287c07b8de9151a2a842f785f315522a746ba8aa519b237ae55e88f3153137a650f810f151203dc5418a7d00462a842f785f315522a74028812b0d7606ec2f285e9184a1344105809d051e0bb41454de7844e1cfa6f2c10f15120e7454c4db7957a33662d88a1f01ee29f40158027004619142ec89e913d6246c48e8a5114ce221444c8cd90eca1d643e18aad15621b6426a87111b6e179a6f1c65f1881378645788ad06d2)) (q (ReplayFast.packedGroup 6 0x2b9c591810300a204046288f8b183e0e2c5c08c3d1a763e3e34a8f89037e054a7c5c6cd14a2295c5328a41143628fc51586f9106e1ca40f88f8a9f1b1a544694f8b8602089c1434f8991b62f6c4728bd711ce2f445738b230d3a1a5404e8bcf062218fc7ad8c2c9f0f16ec4404c5195ce2c8c55187f911a61a7434a8c51013a2f3c153863f1eba30b419b8f7d87162e024e7c7fb0d9a29d453b8f8714aa29044e28a1d145228fc52e86f71b5620d44e784810aba1322512c7fb0d9a040c02881011efa22ec33785e3098613442668dab013a008411d8a249efb1fec3668a7514ee29545208a1d145228fc37b8dab106a127c2618f7c9f0f1fec3668a7514ee29545208a1d145228fc37b8dab106a14dc24084ac9f0b169c0e18f6a9f0706640b781c89f0312dc03b49e980a227a27bfc05115113df62c28508944b289c5128a6514e2286c51c86f9106e07c418082869ef71e4c4454f798f1a222a7bbcf53106a3ab67568a249eeb1e5c4484f738f2e223a7b8c78f0e1d3dbe47d85a710dd3db65918aa308f611cc47883e107f20fdc5ed889b00ee1f0c2d1886a9ed71fb44384f69896614327b3c14307b13d9641b8f6391363d8669a8a3a9ebf12dc3874f5d87be0f5c0b98c649eb70e141c58b8107ea11ca6adc7c30f711fb63f68d5a9eaf2eac46d8bdb11ca2f5c3fc8bbd16422b943a38f5716d21e0c3c78bd517a61b343e286f90dee1c9c41a88370902157415a83090992262c7acca5d139d3d5e118881d17a93d5637c86ff0d9e12b27a9c6cd0ff61ca27a8ca5514521ca277dcae715463bea7a7c32f084e0ef27a6c62d05a605cc64f8076888b1b6426987428887111404b84429d633ac461d4f4b94523d2652a8a7511793d16667834e9e7f198433180769e7b09f413d85109def01cc03a84149cbf1d2c4428cfb0e5539761b5836702fa03c2657ccaf1cb700cc38a4d118a9e16a264dcc9b1a2202440498ad718f2396c3ec8e4e9cb7102c72f4c7991ba31e2688cf451cba23746888ef705de206c46e8e5d11961a2c7a28d791e7e3cf472d4f3b948a21e277bce5d1e8a027434f8dd49c1308343884c9b9e923d1446e8d791cba0d0c79d86950b76233c4658e091936206c04e81a71ded3d2646e8d949b33010c6cc4f3b9e8a397446e87d9101a393c4668f3b078a326c3de80191c293d1e40d843d11993d1634e8c989e871e1438c4f418b7618c279dc8dd1e76222279fc86910de1fbc2d44f3b91ba397446688cb0d3a1a7c79d868b0f223cf422082ef1cb53cf642b85a90a9a22aa79dc439081a103c226809d150236bc03b88ab0a9a21b272ec8dd1cb93ce604e8c9b1e6f1a7c4674f3583fe3cbc7344f3395fe0272798c1a70bd53bde77b85ea9273297449c4f2f9a0e0d3a796c7271ba61bda795c8d3119610dc4834f2986520d3a647cc8f06f53c9e46a88ca9e4b1d2437b49eb94aa27aa78dc3d511013b8e52a8a1c98db31b4440495994aa2562770c91d1dc23b8c59d8f1b0b76178c26185e516463c9458d4f139e2629da792c08b159623b44c3888d11122c4c1d583a90e8e2c2c7128b0f01c2220436586db0dc22cbc59981ff19813c8e470888c9e4323dc6ca4f1f91ee363278ec7b50c6d3c6e48e8ee3167602bc055806700d619b436388f916353a6e366874f1d353c263e28dab1d6a22624ebca5513ad3b8e7848ee3123a02bc055806700d61b1c3364ee396363b8c59b806700d623ec3364f1994ce3c5e740837c934f27044d34f158db61c3a789cc8d0e4d3c463da83de9e1b1fec74b4f0b8116019c781c0cf02a138d636687c51c693bf63fc87b89dc73b842dd891d1dfa2ccc2f184d51dc62c7a77ecf0b1e122cfc77e8ee10b76247431c85e31e062d0c48e80af0156019c035866d1636239c3634f03898602b405587fb1e1a294452b8a5314ca290452a8a63145629d444e872d117a30ec1f0823108422c5c5878f0316363c3e1d384729e1b1fec26180ad01522a1c5658885070a0e3c1c8838b16462c3c5858b130be6040458f84cd0042082c143828f044e1e3c3968b2f1237289c3e2891a9e173b842dd891d0bc93c2677086591e0f2cac782c5ef16453c0e0458acb1e03041c7128eff81960f6277ec7691d222c7a77dcc5111013be60ff83529a03340445d4ef789be007400f84990682220277acec50bc93b3e05780ad1d9d391e05680ab1c8d3bce3a48dab1cfa22fa778c80b10d53bbe11e873e9ddb1fec3934ee180ce01ac770866a9a6f34dc4424ee78ee61cfa770cee11dce3bae4798b1a9dd322f468088849d2302bc05487470ea23a442874ee780ce01ac3334ee596763b8e2f98b229dc3247405780ab00ce01ac36386669dbf29dc41e8edd948228fa76dc33711013b6619d88809daf1b6410c87770e29261e05680ab073e261a76ac78710e124f649e80889da71dc4387492d80ca24b44ecca5d13b21452768c81d11953b3e3fc8e5a9d9b1fa47274ecb8ff221b2764ce8306f928465098a109d8f29446104ec581ee0df2761c87f0a5231541ea86369d830aa41ef4ebf8f8a1bda3d9c6370f660f7a75ec80d120d3aee0f886f89d731f0c3884eb787921efa626c3e71139246e48d8a631131258e0068c4d12c530b660f87c51859390e3668e429d6b32f45304eb394da34541a74eb1906a3abe5378ead94e228e2755c82b0f6d) (ReplayFast.packedGroup 6 0x26ec2184f9b9a7611cc43e887f18ce3e0c25984cd07b61c3c3d6849c94370144094812b01aa11c41a981f1051d273e5738b2315462f4c4e78b4f14363dd45ec8391184e2f747cd888517ae294418e879514ca11d453183e107f60fe41fb8bdb00ee168c44d87c310e13e6e5a783910ff622145288a5714ca29045318a3f1f3e2f6c1fd847506023a7441b4c519f060f62613c8cd119e160434f868b1e720c4423a847b07f2072250dc9cf0c023dcc5ec8c2718a22f7450d8f99169d310e621808894372d3c1c8888514ae29045158a3f14a2299450d8bd30d9a1fec7a982271f360c0441b87c517b63e964798f969f372f4c5918aa3051207c437c87c517b60fec4798fa498a32f645a78391110a295c5208a2b147e29445328a6314362f4c366871b15ce2c8c47288db11ce2f5c5ed8bd10f8a1be40f88f9b05123e2c113833f067a1ca4628809704953e6e1808311106e1fe463acc8918ea234a613cbd9169e0e444428a57148228ac5e986cd0f2a2f5c6138bdd0ff63d4c6d584c31f353eb643f8c251f570aa41eb4fa588e634ec7c18337067a0f6c16182229f372f745ec8b4f072222145298a5514ea29445328a45117a0ddc4fa4c278f2a2f5c5ec8b4f072222145288a6514c62f4c5738aa311b6239c5ed8bd10f8a309c4f48f8b91b62f6c4738b231a763dde1f0889a9a770f647c18472984f0a1461349e990fe318c63349cf97a618042708aa300a227a40958bd1037234ec7bb8bdb1eea2f647cd8ae71646273c5ee88cf0d3a309c79c838b06222e041fa84749a770144095871b15ce11c42348f7317b234ec3ca828d051e089c0ef824b03e20bcc7c5838b17023e3e19b83d69f171b344428e5f14a2130c532850d1436127c37d4d3b95460144094812b02ee11a47b98bd908e206e44f48bd115ce2c845508b2317ae34ec5ee88fd131e307c1c58b81066e30f407583d702a636fc0f082c318d6008403b88b3099a12c42a78508931f1fec36684e1049a294452b8f8b14ca29043e387c9143628fc5158f531b56089c11b84c3050e07c437d849f090212b428489c90b0a293441e898f061134ee09581b9025205dc46d8bdb184e0e2c5c08c3d01d63e3c0a98c878b761792613c7c5183e30b47c5863f0ff23e345e74601849a2b9c5908aa115ca2c8c55180f70c021bac3c78f5717020c9c6138bdd111e2f64643838b110a294452b8a53149e29945208a5514e2265451f8a75133e0df41bf842f085a089c11a8d3b169e3e845ed8fa506023ea418e8bd69f531fec41b883d0f9a1584044893b14be3e9e497896d1966081406f83529f4b11d41448fa387c23da60f8834e9a771e3c081805102020a341458311041a027401084d11ed1321e3c7888f17b2309c5ee8f5717020c9c07b8c87169e0e244428a5114ae293c5328a4114e2265451f899f06fe089c7c98f9915ce2a8c3fd8f011f45321e7ab8b810f1e01444478bd9071622141938a51149e29945388995133e0dfc113828d051611c40f88c870259309e3c78ae71646309c46688cf0d3e1a2c34e8f3906220bec23a847b051a0fe408c81c8984f3d5c5c083270f1e03dc5738aa311c2239c4728bd917ae0e2c4428a5114ae293c5328a4114e2265451f899f06fe089c6138f011a763e4c7d1cefb08e6041c18081a1106e0f643e186db1f3b319c7cac4b30e1d3e4e1f084671f2534ee5738b230ff2322446981071c4a1a7406583df054e0272613cae71646040c0288c271a753d5e10c8dbe984f1a742f08c268c032b9c5918bd30d9a3dcc5ec8f5717ba18047ce8b4f072222145288a5714ca29045318a3f1f422f6c7d18bd7063a1e547ca847503360f841fc889b03921f0c2d388709f471fec7cf4fa187f611dc77d819b020d3e7e3e2883711360c041f084749f3b18045e98f5717ba3dcc5ec84e11546040c0288f7717b6273c7cdcbd7063a1e5423a828f051a0fd41fb81df04453dde0288ae716462a8c1fd847508ee0c4418b81bf013a01dc26885970a1212c470685531161273e3fd8aa115ca1f147c589cf183e2f441c581c517020fd423b460197a63dcc5ec8f570c022d3c7bb8f9997ae23ec7cbc5fd17a13e563ca831d110a294c52a8a7514ae29045158a5114ca26545318f6d08e61fe41f083f50e5222f45c0822706ee3e4e1a781f105113c060cd84691e013dde5ec8bdd169e0e444428a5314aa29d452b8a41145629445328a450d9a1fec7a98dab117a0ddc77fc4c313e93bee19f8efe93eb21e445d85af0f7719bc2f146018e362b9c5518051020218045eb831d0f2a0a3c14681df0042092c26682f305f614342878419092a216c3dd49cf8ff6273c7c588bd1176307c1b986ab1eed18065e98f5717ba3dcc5ec860117b62f4c5738aa313ea3bec43f8c671f2313342f14efb87f62b9c55183d7144a0aa46124a2582023bea4fac7fb020219bc2ee88bb14ea3bec52a833714a62e041c58c1e8c032f743fd882d021213845738b2115422b945918aa3112a1f1447e8a25139e1a8c2dd88bd117618045e7842f085a27d433d89189eaf2b9c5918d651ee62f6436684e111ca236c5eb8bdb0f8a3e445a78391110a294452b8a651482286c51f8a2b0df207c47c987f9106e1ca418082d9044e3d5c1444f9395ce322446981071c4a3e24065846907b13e464728bd711b62f6c3e288e717a2))) (q (q (ReplayFast.packedGroup 6 0x319c7c549f589861c944fa4f898d9a3bfe77f8daa939712044e54d6594a6295453a8d3f1fa9318630083a917b20e9c5a7846f18862f743fc8c6117aa31d626a87831ae131863fc87fb17ae0c743ca8f6f1f2d2436486800c98a3314423c49cb906e20d41848537132212b450489ca98872b9c5918d6488df18041d48bd9074e2d3c1cd8b8108da118c1c2846f17a61e3c7c48327049a31d45ea8c611f322f642708fa517ba2f644428a57148228ac79c8a5314aa29d451f8a5114ca2654531832716422a845728bdb1f0222f416d8c430f9a3e9c1848a5f1319310e5ed882d106a310c44c4fd5949e29c44cf8a57148228ac1bf8fd18e5a3f3e07b8f77898617a2630c8e511b6239c5eb8bdb18c22f4263ac78f15ce2a8c26a86d91bea1d0c1138f7698c3221452b8a41145628fc5288a65132a298c1938ae716422a845728b231e723f44113823718ea3f3c3e68c61030a3e9c52f893b131a0224184858910793e9e3e68fa69f9f2c845508fce98eb2b9c5918c751fa70a9c17f4fd1910a295c5208a2b15ce2a8c39684c31f5a3dda7c4cfd117ba3e245eb8f9d8ff22b9c5918aa30db61f5c3dc82a110d60a9c2d1859d00ee027409f8f9d07b13f464738f969f9f20dc41a889b0b1a0fbc1f68c5b8612019462d898c88df18041d48bd9074e2d3c2378f989b7736ec1eb4fc9949a2722237cfc90c020e141d48bd9110a294c52a8a7514ae290451f83a7169e13842378bdd1f123e944168bd917b61f1441a8c2d188714e46214f898ff21fec5ea84d51ae111be1c283a917b20e6c5c08885149e29c44cf8a57148228fc5288a6514c611bc193824d16422a8446d88e717b62f443e28f890ff2226c41b883507de0fb42c68065125e297c4c683091f9b0b6c16c837a9f1332247c488d29f931e543c18bd50c020e141d48bd907362e044428a5314aa29d452b8a41145629445328a45064e0e9c5a78fc91f2d3f2e15383d69f931b345eb88e717ba36ac3fd8efe9f4711d47d1828e938f297c4e34fc78f861f145ed8fc587f622b27e1c3fb1e7e22c27e0c81d11993efe062817101e53ef60f082229f7701440914fb983d2079c1eb4fb79d5e20da7dac05102553ece31f88989f6301445a74faf903e1cf27d4c077096e1f843874fa198ce133c39e4f9b903a234a7c5c1a107b11c4e3fc88d28c032b9c551860117aa13543c18df50e261b647ab888f0e862e045ec8227064e0e2c7bbc885149e29c44cf837f01ee179a389caa315ce18045ea84d50f0637d438985e6939f11d423d83f9033e0722389c7131eea2f645918ae70c022f543c18bd309aa2a8c7bb831d06222f5c4e78b4f1f420e445ed888514a2295c5328a4114c628fc7b68f9e9eef13543c18df508ea11ec4f483f507f20fdc0cd81070392006c11185e305121a2411f809c8e272a8c573860117aa13543c18df50e26179a7b6c7f91ae137d643d8c2318491c4e3898467062218045ea878309aa2b9c07b8df517b2273c5a78391110a293c538899f1df6041c0d083d910fa0c943a18d3b844e0dfa4e7cae716462a8c02881030a1e143404e854b0ae612fc2de85e28e272f4c3008bd50f0613545738b2315461c4c4f48b4f139e223c5ec83911f1622145288a6514c63ddc5eb88fb1a7611a47b64d3b8f0613542398d3b10fa21fc3a18cd90bd608fc0cf809c9f173e945a74f77905a2f6c47e87c5113617a41f086bb08e5273e5518b2315ce18045ea89e9169e1e0c6fa8bd907223ddc4428a5114ca298c4e78bd71e023db64058f6c9eef0fec78084729beb1e0c44749e98f061354028828f051a143c0ef823f184a179c2f181030ae60272389cbd30c022f543c184d515ce2c8c55188e111ca236c5ec8bd717b61f143898b4f072222145288a6514c627a47c5887d10fe1cf446285ea93d323945eb88db139f2f6c3e28ae71e023ddc23947138f061354028828f051a077c11f8c2518ea23142f14601849a2b9c5908aa115ca2c8c5518601139e1bac3c78f57111e2e045ec832707161c4c4f48bdd110a294452b8a651482298c4ca8a3f184e11d423b8301063a0c5c5eb87fb106e20f43e185851bea2d3c7c088ad17b53e061c5888514ae290451587fb1e72294c52a8a75147e29445328995064e22f4217842d1f513ce611a86d50e5137d63c78051037e3e042884c2796462a8c1f083fb07f20fdc1a78bdb00ee07c425b889b0f861c624f4c8cd119e309c34e80511e720c446fa47138f1e223c5ec8f5717020e2c19384e1110a294452b8a5314ca290452a8995147e29d450d8b4f0e260c0418e8bd713d22f743fd8837107a14ec7d28c4397ba2c8457288fd0d4622ec45e85610b22065c2168c4293d3119c1888ae716462a8c7d68c75118a1792389c78f1eae2e04193888f17b20e2c4428a5114ca265450d8b4f14a6295453a8a630e263e644478ae716462a8c4f483fb11e63e6a4f4cbdd0ff620b45918aa317b623f445d866f13d20f841fc846907ee227403b86390b421b024f4c473037a070c5518ae713d20f64730cd751cc21792389cb4f0f1e223c5ec8f5717020e2c4428a4f14e2267c52b8a4114562944532899514c60c9c1da8ae716422b945918aa3116e239446d88e717ae2f6c7cd83e107f20fdc7c9834f00ee089c0f884b706fe0dec07d89bb0e521b2c44d87c30e2526ee3fe87ff0112) (ReplayFast.packedGroup 6 0x2b9c5918aa311c22f6460d87690eba2ef45e988d30db21cfc39e823f09a6133c04e8c67132b06941ec4601915a3614457446f8fb61f7403b42858c022f642378bbd1faa0a1249dcc41115924d615083d6850b0a143008bd908de2b9c5918aa31fce2f4449a8bd7063a11d423d83e107ea0fec1fc83f7038a2e045ed807700aa0c9c1c588850b4a294452b8a651482298c4ca8a2b11360d3c7d187c303e21e243be886d050e2f4c5ea87f9044e1bbc39449359fce2f443008bd91fda0a142378bbd16422a845728b2315463eb45c0838b110a294452b8a5314ca290452a8a63132a28fc53a8dc3126a0c0418b883d106e161c3e1893b1f862f6a49dc38b064e22f4216842f011224ec52f892f14de32ca49acdc30c022f647d68b810716221452b8a41145628fc5288a65132a298c1938fe717a20a14237824d15ce2c845508b23154611d423d83e107f607145ed80551f3e3e8c44d8bd3126a1ddc79c8bd49b873f9c5e8828516462a8c6e183171fde2f6c1fd8f3f08ee22c40e18c409fdf3f9c5e88fad1702370c18b83111fda1fec5ea860117b20e2c4428a5114ca298c1428fef0f8a2f4c3bb8fda9fdf1fec5738b231546226c1f08477038606f403b8fef0139370e7f687fb17aa1b843fc82851b8611d27f7cbd50b321fe428d868909ba160a49cc93901113fb65ee82851fce3fa45e84feb8aa21c5a7f4c68b119d3f9e3008bd908de3f962fc8bbc9f5b18045ec828508de2ef41fa84770bf22f440e28fac850b18045ec846f177a0a147cccbd711f63e627f1c64f1fc30fbc44e4fdf85d20b9c1bd4fd9885e3f5e33c88be850b18045ec846f177a0a147eac3a71f5b17fc5a74e3181be0fbc1a84d37842e0a8416a4a6f87de2274522c16b06a10a163008bd908de2ef41428fd8940f02746338fd68c1328f451c8a5514e228a45298a6f110a22f41c5837317023d4c7ab8bd2850b0a147ea8bdd105a180444a88fd1fb61a8c5ec846f177a09345738b2115422b945518d370f8a1f345e98f5717020c9c1c5888514a2295c5298a65148229545318995148a28fc53a88bd117610b421786091f5a0c0441e8587011224ec49f8a5f146624bc5038cb30cfe0fbc718889c8c1319bc3e28bd30f862b9c5908aa116462a8c1f083f907ee227449a834f00ee18e40e681d503e2309443c87190c1215143168bce9a6f0a147ea8bdd105a180444a88fd1fb62f645738b23154634dc180831108ce20dc51e8a3914aa29c45148a5314de221445e88bb07160e441b9866f17022d3c19b8f5717a63d4c5ea8f01184a36fc0f083d69e03178c2f284dd0206027269bcae71a6e3c027edcae716462a8c3fc87fb17aa1b8439e873f09ba136c11f823d013a008434681bd029204140d642858c022f642378bbd050a3f665ed88f31f313f5e7eb83d8926b1f3444e834f06a208140b58971126a32ca7c0c065126b282449a4efb913620dc15b83089a6f0f84234889b1eb634da142c6011faa2f7444a882d11fa3f645ec8ae716462a8c7ed830106220c5c2388467050a3bec3bb8bd30f8a20dc51e8a3b147229545328a7114a6298c5378c1f113222ec1c583910c7219bc5c08b4f151204b436080ef020601dc2cc809c9df718045ec882d08de09345908aa115ca2a8c5ea87990dd63d5c5c0838b1f0222145a78a5714a6290452a8a89025a28fc53a8efb107a22ec07985850cde3f760bf86c09fb718047ea8bdd112a20b447e8fd917b209345738b2115423c041f083f508d22e047ad8327110a294452b8a651482298c4ca8a2b113622741a783510f8a1f340b58bd319661ddc4988bd5149a3ce44b782049e0311cc35d81c3038a06f478085e51cc221fc1ec4fd995ce2c8c55187f90ff62f543708dc31f5a0c44137874509ba136c04e8c671eba0f641548fd7829200826e1cae716462a8c1fc8c650792370a7d6cfad08e61aec0e28f010bc93f563008bd908de2ef44738f989f4f1f0c38b4fa5977a3e662fc8bd09f2f18fc5e74f8b90d2153c4374f639eae2e0277fcc6700420f6406888808c0318046214dc194aa287451486f709c636aa621c3a91119309e7b188348c0318041d4846f177a238447b88ed11f22f745eb8bdb17a2163c6138b81064e310c447878117a9310e6218c6d97a631863c6888e98871f143668835147a28e452a8a711452291c5378efe984f23b45ed88f917a223dc5eb83a915ce2a8c19b8f571b7e082c5e981f10f8a20d451e8a3b14aa299450e8a630df22264365863f18da2f3a300c3a916462a8c3fc860113ea2f5c3c9831d10d211d443783f907ee153c03b49f58ff223345ee87fb1a862f52300c7f915ce2a8c47088f717ba2f5c3fd8bd50f021b8439e873f09b608f46338dc088df18041c283a917b211bc6218bdd110a294c52a8a7515462b9c4fa8bd50f0613546fa8c611a7e178a4facc610c020e141d48bd9074e0e6c5c0846f184e2f5c18e8795169e310c5ee83270bfa2f442d389f510e135960e1847893eb1f0c4428d6514a2295c5298a65148229545318a45145629d44fa83e107f6226c5ed49f596462a8c23c89f503861c9c3f68f898d9a2f4a613c601070a0ea45ec839b17020c9c1d3846f18862f74630888514a6295453a8a57148228ac5288a65148a26545318ae715463e245e9878f184e22ec3378fad0bca178c77d84cd020e)) (q (ReplayFast.packedGroup 6 0x1dc35282850e8e20bc5e984d5096e1b643a1826d04c6273a417c271063a2f5c41786a5050a1d747b44271905e1a9413582851f3a2f641388d1117a509c63528a0707ee2c8c55183f900ee0a143a384b7133a135425b86d90e86099413889cf8e32153c285499d933a281c1fb8b2315460fe403b86a5050a1d1c2d08fe6933b20bc23d86a5140e0fe4142874715ce2c8c55184d513d237d40e489cf033617aa417c6a504d60a143a38b231546281c1fd83f907ee01dc6288dc317a61b6425b882f1dfe210c387482f940e0fe45918aa307ee01dc142882f04d61a941f0846308ce0fec5ed8c5117b211a47ad8dc317a612dc1fa8b81064e1d1c47385a117ba3d8c4e0899d1f261cec2834f6394da29ec44e88bb0c7219bc3604eff903a23f26e1cbd91a231d74633c80b17ad314650384631b85281e352826b101629bc5ec828517ae1d745e986a504d61d1c5738b2315461b646288a070fc61ea43f0881f1f320f6a628c2fb05ee1d0c1eb84cf18cd28ae028812c8d4b0a143a38b2315462f543528a2b07f20fdc03b8c5117b2306c3a5831d0b463dac5e94c5187521d1c4494a2b8d4a2f5413582850e8e2b9c5918aa314562f6460d874b063a2f4c23c8f8508ea0e9c628887d08ea0e9c23c8f8307b61ea45034a2b875211d418e8efe8d4b2f54135882f050a1d1c5918aa314de2f6460d874b11ca23c447d884317a62f745ed8bd11b0a28ac1f083f507f20fdc5c08077064e12dc38c81f1069e26744e08a6d14f6227435288ba94570a145378bd918362f543a58bd304d6210c3a38ae716462a8c36d8a078e1e1c447b184b7042e01da4fac7a90e2109ae142874716462a8c4fa826b177a281c5ea8d4317b21da43b18bd717a60c7443486d910de1fb41fc8479038633646884a07850a1d1c5918aa30ea61d5c3a68bd717b22f4c18e886907521fb41fc847484d727d4142874704d60c745eb8a071a8628ac5ec426b84d60fec5ed83f517020c9c1fb8b2315460fe403b83e113ea0a143a38f8b17ae281c7ce8bd90eba0e2c5e986d9096e1c3c70287c303e23acc44d4f9f8fc21c62503c9f51dfd09ae4fa82850e8e2b9c5918aa3140e0c745eb8eff1a862f643ae826b17a53e6604e813f00ed3bfe1428747183635045ec4a0793ea0a143a38ae716462a8c23a83a9074e2f647f88fa118a23dbc5eb875d17a61b6450349f5850a27d418e831108ce2f5c7cc8f9f177a1d7c5e986d91dfd3e7e5518ae7050a1d1c7cc89f508ce2c8c7cf4f9993ea0c7423682850e8e306c4478bd89ecf1eb431a4f638e1e1c44259820d18ce3d9c01049f5850a29bc5ec89f5177a1da47cc4d85870a0e2c7b149f594de2f64142874716462a8c4fa83f907ee01dc6c28fad1f513f5652a89969f5b168c43585531fcd3ea65ec8d850e8e2f5c3ae8bd30db23e8a6c2c74716462a8c5ea8c1b0e96168c5e987ed10d527d65378bd913ea361447d8bd1050a1d1c5738b2315463f527cfc6e1140d36164fa8a6f17b20a143a38bd714571d746c24a078e7e08fc7d649f594de2f641428c1b11f62f447f7828517aa1d2c5e9847318361d1c5738b2315461f5c36d8dbb0f6e21ac15382a10ade168c04e81b500ed20be142874715ce2c8c55187f9145620bc18e831717ae27d45ec8c1b0ed21d745de8bd30db209ac1fc8fa884d71b647d08f5d05520c5c1888a0707b23e7c3a087e104d601dc659c16f08ed20be51587f9050a1d1c5918aa319660fe41fb80771f162f5c4178bbd0ea61da45ea8f699a862f62417c28514561fe43a38cb307f22c8c55183f700ee3e2c5eb882f07ea2e041fd8bdb064e0f847ce8bd907161d745e984b71136299c3f08a550e32265c7b44f9d87523dd2659ca2b0ff20a143a3847507522f647ce8bbd0ed21d8c6598bd69f3b2a8c57382850e8e1fe4515847507522f641d38ff31f422c8c7ce8c511ede2f5a7d0c87d1f413e761428a2b08ea0ea45ec87f9074e23345ee8ff30e8e2b9c5918aa30eba2f4c36c8fdb08f23e0c7ce4ff38ff23fc63a38bd518361d2c659c8690fae2f4a515c2850e8e2c8c5518a2b17ae0c7447b88fb17b22f4465983f907ee01dc7f287f916462a8c2d1846f10d53f9e26a8506996728ac5eb88f717b223ec18e87f9050a1d1c5918cb309c21d5c3b18bd517a61b643eb87b710d615bc2a185a899672ef45158bd711ee2f6447d8bd1063a1fe4142874715ce2c8c5518cb317aa3f567ea846f1fce3fbe1d38fed8bfa2d3a7f3c6e108e605bc7cecf9d07b53f563708dbb1f3b0a9c7d64cb394562f5c47b8bd9063a0a143a3874b1f3a2f4a515c7f9050a32cc188846714562f743fd8bd50dc23bfa7e1c4b309393eb639f873d1f72281a7cfc6e11b760aa4503874104c61c4277fc74715ce2c8c551873f0e7a3ee41318a07177a1d7c5e98eff091e3812503c4d3099e281a659c285105e1d1c5918aa319660f841fa83fb07f211a41fb8b8117b601dc193889b14ce29544cb8f9f0ed21d747ad834f177a2f4c0f887e1096e1c627cfccb308c63e7a7d1c7e10f6e15143874f9f97b2370e1428747111d36165e986d91b3d32ce3fc82850e8e28ac5ee87fb17aa3f6c3708a2b105a0a143a38ae716462a8c5378bd911fa1da43ae8bbd17a61f7c4598dbb0f6e1c3c2a382a1096601dc633817507b129be14287471afd28ae41682850e8e) (q (ReplayFast.packedGroup 6 0x16b605785ac8b5702bc2d540f1805e03c2079c02f01e50c860568320863f02b418f4323815a0c8a0e3c0ab038d014e01f805280ab00fc02a41c98156072250dc0451949041e02081068493010c12442438086090a25cc033097103d601780f4844b00c411241cb8156072a123c043048d092e021824a848b010c12244bf806612fa25dc0330975130601984c0844700c4111421f8062087a110c03104410876018821c939702ac7c1496b805e3efa20cc0330831242636686d30daa0034102890914ba25aa4d1c1810cda267e03a841e932f149c31644458b2e1422142c6930c5909c647b8f7a84d709ac5738b23086610d404e827113960a1418e8ca90efa21bc2b88d70850b2f5c4e5827104d610dc5ee8ae7164610cc21a809d08420a141c283a9074e11545ec8b4f0bfa2f442228f4914a6319c442859b0ed22ef2222c7f90dc2286c13987450ae215f4363428597ae272c138826b086e2f745738b23086610d404e8421154628a45ec828517a2268c4cb8b81064e0e2c4cf84451179267e21087f90dc2286c3a38885149e29c44cf837b044e281e26e874493472f644e5827104d610dc5ee8ae7164610cc21a809d08422f6c4d188bd14ea29cc53b8a5514ca29045298a63147e281c5e987770db2361444287691f5e134c5de4a078eba1f1460f8899106a0e4431c8585169e273e0e286c8934709ac21b8bdd17b62f644e5827115ce2c8c2198435013a10843fc89cf17020e2c50d87470eee22145e98a53185a295431c8a75134622fa4e7c9cb04d610dc5ee86e10ff22f6c5ec827115ce2c8c2198435013a10847ab8bd30f8a28945288a5314ca29545318a75113222fc31c89a38cde281c2b886be850b28a45ec8bd7139609c4135843717ba2b9c5918433086a02742108aa3050a2f6c1fd89cf132e2e04193838b184a111653a8a551346294c1bd8c1f110a089c5e987470ed211145de4c25884222f24cbc3fb132d273e5918aa30ff2273c53a8a5514a6265c5c0838b14361d1c4424997866e3782142cbd9139609ac21b8bdd15ce2c8c2198435013a10841da8285132e2f4a142c2851fc927a675788bc939727a45ea827104d62b9c5918433086a02744e58bd10b3e30945ec8c5308aa319e34486c698a731b45738b2304d610cc21a809d0b3e0c7421b8bdd0842314c6338ee916462a8c3a3874b143a1fb45e94c6d87160e445c08b4f07ea07146e24c6796462a8c3fc846f10d9314e1fc81c308f930961d48f7a9397272c1d483a71fda2f624e5c9e904d62b9c5918433086a027461289ca98a306fc23e49cb97b21a8c4e549cf88422b9c55189cf117d30964f482711ef529be2c0857310dd2876434857510e127a65ea826b086e2f745eb87fb04e210845148bd913d20e146818c2093d3306c5ea826b086e2f745eb87fb084227a45e986cd117a29d452a8a1d14a630841c58b811f8e3aec6df49e984d610dc5ee84211b0a27a2514c271188524be271883484e309ac49782710efa2c8c5738435086602743708cd8925f09ac1388ae7164610cc21a809d125e265e3bb86d9132d286e26e8f6c932f13747d7492f97ae09ac4978bd908ba10dc5ee8ae7164610cc21a809d08422f4c3ae899717a223cc5ed87c5143622f45398a7714ca29045318a3f113220d431c85850d121b0250dc26b15ce2c8c2198435013a09c44978bd917a61fe43708a2514a6295450d4a2595ce2c8c5518c1f07222d3c34484dd1e021d1411e8c24943709c4135843717ba2b9c5918433086a02742108a75117e1374503c66f0dc21d1411e8ae7154630942f142858f8a1d741268b211542138426987831eda22f453a8a7314ee29545328a41143a268c5318a3f11320a1429c8834932f24bc5ec826b04e22b9c5918433086a02744cb8fe49393149c370881f0f6d265e3c186e1103e367a497c26b08ae09c4304c781111d0a163e28899113605b441b82b700ca24cc49789311466297c52689b5131a27241f88efb1eaa0c9c1a48fcc84e309ac22b843717ba2b9c5918433086a0274210827117b20a145e98f571b0a2e044f488fb0f122f447f288fb17a20c9c5ec859d0c1229d452a899713460df407b85fd14362d3a4f4cbd517ae306c3fd8ee8850b09ac1388bd915ce2c8c2198435013a0a1447d8bd11397272c7f249cf8ce62f3c2938d4b07a6053c62949cb97a22f643ca859d0bfa13445a7899d80a2143a304c8bd117e1fe4337867309a22f3c2c1c5270b050a165ea86cd04e22f643a5826b08ae10dc5ee842117ae1fec1428bbd0bf22f444798bdb0f8a22f43048a751b8220d2142cbd504d610dc5ee8bd70ff6115c1388bd908b610841428f490e9628a45298f531842089c1c88fb10519263e268882f8b76178a142cbd504d610dc5ee87fb04e22f643a58421050a2e041c58ee88d4b03dc2f4428597aa09c45ec874b04d6115c22e845b086e2f745738b2115422a8c19b8dbf041609fc4c78c2107222d3c6128a25025509c65ea826b08ae10dc5ee8421049a2c8455088f711da23e45eb8bdb17a21fec45e8a7514e629dc52a8a65148228745148a63147e31b43fd87491ea61b343e28cb71b5608dc41a86f711360aec2c789ca84d709c45de86a517aa09ac1428a6f17b21da463346a5850a1d4c3ab874d17ae2f645e983a911ee3de2138ca0704e20fdc5918aa307f2) (ReplayFast.packedGroup 6 0x3a766ee81ff14ea3f5479483e1208e31bc74e50478d9a29d47ea832906a6223482380e120960eac5ab9001209b17b45a6504b8d9a2ecc80090498bda2ea2823cbab17aa0eac8009045969e17ec5de4e9d94ea3b8c74e86f8a0832da482090438bde2dd2820cb6916ca22341d585f1168940fe0708b44a07b17b45b3503b8b72244281cc56718bd28c637d8c2f0a7e31723eac7d500ca28c281bcb3115ea317a81ac76f178540ce2db89f6a0633404442502f8e2a1c3c816c2d1043940ae1f181fb069d40a62dc85b7026a30c2496c9490c261854369852f0ab604cc49650278ff2409636d87df0f6e22ac4568c9f2041408e36d87df115622b4387855120430604333501f9dd2109c1c382311d073a0c7de501d884e31fa80dc7730f162f1280cc3ab1125405e213837ca02b27dc809ca731175404636c87730e79403e36c870ea01b15c42d4500b885610a462f50098ef2222a7f9c32f1fe5401e8008ba8a00b04dc6275003929e24c2800c77f11113ffe6208d0f11592c9e5938019002a005c50449d9895e27644e24ffd865227da7fdc3ab111927764ee85149ff322ac457840f18813fde4aa893c9feb3ba47f9c9f714e53fc60d8891712cd3fbe00689d49fdb145448889dc9fcb1b344fb4fdb93b614527e3cb65072a2df27dfc38f07162d827dec32f06f53ec614d87bc9f5f1a7434f80189f5b15cc2be850e9f533c2424c85e69f472d943b08bb49f430aa47ae4f998b1a162462f4f9387220e3c5a24f85892218d27c1c1a502a53dee1cc804904c13dae5fb863f17d53da617b82fb03dd3d8e12087449eb72e8c7abcee918253d4e154846f0f713d2623787b69e77026c2bc8f358f822b3c1554f2d8afa15e424e4f09808a01042f34f019dd22d2277fcee917253bee0d281509cb700c472d4ee9884e22fa75dcb9b172a17ec5a44e4398022de47218c089d5f16043508097035220ac39a85e69cef00c4017836a9cd31ba472fc339110138d642488550f6d38967128e350bf217fc5a94e35978217f45a64e2597e62d6c2fd8bc89c431b8c39e4e1d8ec21dac5fe4e19867222040f283669c2f0da41b78339043d015e05480569c272dd45d18b8d16062ff2708c01f03d6383e29587c09c1b1b9c37480209b870c841668dab85821ee2629ca090c7e2952583cc4d11321f145c34b0387ce1f145718dad11352bfe039815095f700c4017836e95ef0114021874495e71edc56787f695df1ee4575c717159707845654ae78ed62212571c1ff19852b7e1b58369059e087a56dc77f111d2b5e0ff834e95a714a424e4acf8f6e0b1c3e04acb85860872564c1fd196d2afe3a78f34950f23cc70b4a818dc6370a53ec7491b55008655b802094cb2a8c5324a5f9536297a52ecabf14b929565558a54949b2aec5264a4b9586292a524ca9f1491291e5498a4694872a2c5214a33956628ca50bcaaf142d28565478a1494272a5c5094a09954e282204eca87013927fe54389fe93fb2a144fe403f805a00fa01aca7f006926fe01189be94e300c46294057805a015a029c02d00a501560168054809b0284026404b8142012a027c0a1009d013601b804c809700dc025404f806e013a04eca810139006600c809c802f005c04e4015802a0272010cafb00412996573802094bf2b7c0104a5d9606008252acaef0041293657f802094972c1c0104a4995c60082523cad70041290e567802094672bdc0104a1795e6008250acad30041284e56d802094132bac01049ff959600824fecac90041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d401049bf94fa008204ac09500410106020802080cb26fc032400d937e0032044ca09011124565048914926728cc49949179466245a488ca4d122127c652689f092df29344b74955949a25524a7ca4d129d24ae526892a8daf297c36b49f994be27fa4edca5f13b5260e52f898292db297c4b6494d94be25324c0ca5d1301252652a894893ef299479d448d94ca12320eeca6503b9270e53289f8935729944d5494794e2251a4e0ca7113ed03064e080c0935f27044d7493f942624fa4b4ca1313f921e652588789293291c43c4947948621e24a2ca4910f11b5e50a86d69283285c36b448d938612320eec96903b903064a480c0927f251c0604937928a0302044c941011124ce49f808880cb24dc03249319262019248bc93300c9003648b800c922b2454006491192220032701c7491e1126ee3fd89ba9beb1d9c73b4de18d9a3cb26e1c0191c1d30ce01d8c328c0302ac3004dc18ea638d26d1c0451c2536164788e02921300a44844d718d9a397a6aec6db1f4535063c68d409a230cdc6ae4d038e9e39a2655c6e51c3932a63728e20994f23cc70c40fd807203f2185c0a5061532963708ca6861b029418641b1814606c20d9c0a30365039e01380e68613029418442078052081a101c029040508160148204847300ec11c44c9807a1322265c03d099512be01584ae895b00ac2564591814e1642636c6e519550136012804c809700940254595814e16522c9c0a70b25013e012804e81cb009c0724c678f16223a629c2c31f7930964768fc494c70e7c6df4a5387363d5a4c3c8ed130d29060228da2947f00cc7084a2980663832512c0411c49137e02284de897b00cc25e4057807e015a2d4c0af0b51))))) (q (q (q (ReplayFast.packedGroup 6 0x421445688ab081a3b846358033155e1c647a18773156e1fec5594de3a12207fc1da8ee90cde3d346f190c09e9b019c0348ee1082a22ba6f1d0b70b76378c7a650c183fe07c43fc83b5115a22ac32f841505962ec485490c10e222ed436c90c78ff62eca860c78510d142fe2f88b4aa1532ec482587850ff62ed2848c1ff065242a4848842b217d42a68549085a16e421486250a994ea3f5485d5091a15219bc33b9090a15307fc5d887df03fe2ec40f8904f203e1c4436c8bb2a0a3427c8288679218242a461d50c59bfe310285ec78b111142a61948a7514ee3f5476e8ce5213640ac79483e1115e22b4770865f214a431485e90a8a18b29d47ea8f2907c222b43e188af1dc23b8c8528329215f42bc1a950c1a18230ea861c6db0e2d430684f81fb03fe00a482886770cf219bc1948a7514e629dc7ea89ab1dba426c84890bb217a37fc8548ee1115e16ec1f08631025e391c1de4dff8cbe37fa85ec7c314fe2a1455787e9156e31bc85350a998de42a285dc8ad11560f842068ee106a231ac85ac0e121573fec545509194ea3f5484d8a73135607ec0f983290c0e42ac2148a9b16362c6456e8c2f0b763d3485288ad07c242441a850aba1562a6c58d90a5215b16ec7a650ab94ea3f5484d8a7313563a041948607115a0f841a883bd01ba038409d895f12aa03f41be5051a13e0ca445d8a751dc63f5481590ad21563ca41a983e101c222bc4568ee10f8642948579050a1673fec5aa50afa16a42ca855c42b117629d41948a7313563a0485f90bd215642ec45750ab83fe22ec53a8a771dba3a04770865f215e1f0c8608e010fd200b401990aaa1832abc62050bd885642f285fc1ff17621f7c85eca73135629d47408329115a42ee1f083bd031a0df2856c427215942de3ef8aaea15b427c45d8a751faa0ca485683e11e520d440ff80e120a142c63ef88aaa15b427c45d8a751faa426c1948ce5115e22b4770865f214a42c41a980e1215a1d1c85a90b7006200cc5578e052173407c55950b78e8e380480c8b54a16b1bac3b0874f216a36146ca8ab2a16b37ec8008c02a15b1f0c53a8ee3215a42ce2ea86fea16329d47ea909b0652339474081ff215a42be1298fbca15b1f0c53b8edd215200b40198aaf0fd242ae55b85ed106a2a7c2c2878b0a2142a63e18daf1c022bc45968bfb214f20dc41a83051f31429632f90a395363102850c6e9053e1ee284fcb65213b2a3c5878ffea1370ca41f280e306a142660cf8478a12f006400a8042a12b0d440af83bca12703dc2f2502d8e2a1c3c0ef902ca12325744c182930782423e05a813aa1131b643eb9088a11b1b6c3f18716a1171b64844c7710e21421e3e3858d106928c60ff86cd1a06201c51850858fbe2cba491c1ff0eca248c794508183fe1bfa833c96520ce2f6a83ecc0d0ff6301a83ac5fb1795359e1718d669e9b22bc4558f4d0c61419e5518b2317563ffe7fc865d0cbe3ffa82cd07d077925964b2902597022e1481285ef171940965c28b810be222345a383ab16f925964b28bd117ea2db45ef907517e60e5483f8bed204a345452d88850ede416c5e0502597a22db45ef907f17da0e545fb83292102419c5ef867d0cf62f445b6907f17da0e542d88b2915522bb419480dd0be62f0482c8a7520b6221452889f7204a408c3fc8775117a2fbc21490838da61b54618505b96da1d1c3ac876b17de416c5f8505996da35cc4a488850d961d1c3ac876b17de41645f8508197a22f7c5b6907f17da2fdc774839514ea35cc4428747204541fe1ca85b116522aa4576832903fe1d944428a511b0e362c4fb906306a61b2c36786d10d9a038c06e8bef121638e425586ff0be61f1c5e08bf120f713543bd8df8a0eb25945e88bdf0b6241ec5f6907f20ea2d4a83ec9af14f541ee5b6832920f6264c4a386cd17de41f483b507f911a0eac5d7507d8bea40045e0507b83fe3774194835320f3038483bcbaf1ff62d4a83ac5f511121e2c5e050738ee61e14838cbef0ff62fc2833d06f06a125964b28bdd20ce17bc609506f87c2337a836c7df0e2d419e8338bdca0d717c45af5069860220f2833c5f120cb2d7c820c88d204f0eac5dd4965a082259481386730bde2f3a831c39520570ca481550278bde409a830c35320bf21cc2e786faa04f41041ca8bcf17b641745288a4f1b0e362c4e18cff117e22ec8138bd317562a8c591839503fe1d9479483e1076e3fe445686390f86185443986f8a0bb22143a387650eb21dbc3b58bd317aa2ef45eb905b8db2416626a8d9f0fd2205c3a187111d3b077c121496592ca2f6c5f48c110ce63ba4339863b0b622af4580832914ea29cc53c8949138628442f886130c2a04cc09b81350a5e41424b2c9651dd219cc5e78e9d17cd414e3fd8c3a9d3b19cc8294d9b9a0e0d4a4b2ca79142229cc4e18a7506520ed474e8bd915722bf45f385b10c7619cc4a485f10c2a184c3658133026e04d4289852f17fa40943ef88ad11561efc0c082c505ee199c155855103c21c5a297c48b0da22434006896513be06c4358852f1b353a7674e867320a62f3a82bc5ed177d41562d985b51215414e5d685f11ff62d42823c76719713a7674e90470be24146444888d209e0eac5aa8773203e2d5a827d01f2095411e5e990472045258e4b181b0a0972ec43b98bb2a08f2f4c3b9901f17a9) (ReplayFast.packedGroup 6 0x1fe45e08d9f17dd440e44883e306520f9c2139101154a2ba45928bcf0c96313453089a919fe0eec45e88bf1ad60b8c33c90dea20318fc3398c4d1b1e22fa6f7c64b189a298467f85ef1bde22fa879cbd50ff62f5a562c51513be0194562800c912322448798bdca1ff063405c813aa1fb08c439650fb8d9a1d3c37d50f9831e41da87bc2e1052543ce44890f317a143d619483e7189a226c2a08ce91402058c0b583bd06a23f544d64a018caa245c50050f391220f8c213909516d143c600b8a14a1db0d5405a80e6a13f005c5264d2b9f02427a50fca1f1a56339284fd0771312020c1495095870e0ca41f3909f1fc6299c5308fd51352425284fcb211542181c19483e7213e22fc53a8a731faa3a0469a89ab06fa31341de818d0c9a41da84fcae516422a84303832921da34d484f50ef9fc636b47184d678cee19e419483e721da299c5308fd5135233fc1a883bd077622f406b8d66a1db19dc33c832907ce313444d864d19d231747c08c2f145e43b445e8a7514e63f544d59077077943b619483e705c6200c1dd87d3135a3f545714ce9865233a2801d00301cd244e5908aa115462c8c30383e717b20e544918bd321da22142fe85f90e8e1d643b58b4f177a16ec5ea891317ad43b619483e714a2293c69a8d8b135633fc6268fe3077a22fc326867920ed43ae0e882af052543a60f98292a1cf17f45ec50d783e6313a83bc32920560d4448b80b512c204ea448c3e311222fdc5bc9065a0ee0e541c99065182541de3258c4d14ce3f5419483e70bde0d4460980e120c922461f1842711222db486e90d720ee0ca41f390e7117e29d45398fd51a6a0d442e98c4ca1cf0ca41f38191077a26b483ccfd520f20d4286bd0dd16da181c873907716522aa419483e721d2435c45e50e986520f9c401880705c62fc45f783bb0dc21de44d689af1faa29b47948ae3113607c475c8beca1cf43745b68b2915522bb430390e120ef0e4c83b50e58652299c5308fd5129226a41de83bb03b60a4c02f81fb0276438e06e8354a1c30ca41f390df1ad6435e53a8a731faa34d44d5909b205631341de865121ae256c71c50df86520f9c499893912c2437c626889b0ca2194c71c8ce9a0560acc6748992a1bf0ca45338a611faa26a486b83bca1bb2db419483e717e60e544918bed21b629445278d35135633fc44d83bb117a1f0c14887f90db61ee286dcbf316da2cac55588850e8e1d643b7876b0bee16ec5f78bc117e22d4c489c6d920a233646cf810302022a0440b801700812246303832907ce192c6268a6714c23f544d48cff077a0eec45e88bf05c619bc33c8677208617b44898b0d15a22d9c49985bb12c2178c86b84d5070a2dc444887fb0f222dca489ca670c0e0f9c1c382e31faa244a86cc0e306a9244e794902b21ae07cc48950438cee19e4821864b189a299c7ea860707ce17bc57e8b39185e25741c390d78652426c1a880dd027543561ca832907ce294469a8d8b1356313444d90631e52426c1a8854103e6037471c895b130204ec869c29307810f8e1f19024a1a32e2c3fd8b88a19f17c45a347f5915e22b43fa8c6aa19b17bc5c250678ef6367a487c965128e1bec199890e92cb1b44367890c87c725941f18bf520ce2eba842c6db2109282e48c8a0b0cfd42767a1819506f9419e5958aab1ffd0f8e83383e3213a432e2f88b5ca19316cc2da890ca18b127c38a50bb8f0a1dcc6068c07215f1fec741c2311d0622f2852c1e70555427684e8bb8a13f16ec6f1509d8bde3fec6084de3934229cc1be88bf01ee348a1f1d06712ca0f8c6f150858fbe1c426f1cde317753b3e4a38a190df1378e5a18ac31ffd0f8e6f183e31d9e2dd484e8fc69d9f0f8c6f183951d9e2eda828c4d50bcd3b3e59d8abb1ffd0f8e6f18ecf213a17bc1f14f0b8142029413043e3884e414484283290c0e17b42f885bb1792429445f88bd0cde19e433b85e3098613546028f0b0e9e1b341f283e319822ce457e8ab90bc6427c26a89a1180a361c3a78a30a14b29d45398fd51d020d4c2e489f70d9a301426a8ec50bcd427e59c8afd01ba03847a1509185ba0b9c12c508583fe17bc828cabb167638045fe4ff7916218c41f0812f07793b3e6f18ece9e170ca457e8b391e16264c62389a906fa3d0c05c83bc9e170ca484d835101ba2bf459c8f431e1626827a1c37d1fbe3fdc07e4f0b93560ef46b383ba9d9f17bc5db4de3a13e0e1c84f83b520a2378c7a190850cde19e433b88b9212242947708ecf166e16ec78686311e162202852d0c51ff617c45455091865222b445590bb07c21034770899318d6311c4d48a7f150a0ef41dd82e31266255c1be80b90be203f2842d091210a42947708e47115e22fc1f08a751faa3ca2852d09f21223ba43e1832914ea3b8c7ea90aea12322b41f08f291f47264c7a6ccff1dd13d0e84f90511bc60ca41da8f4d1e8619bc45c8fa3212226b485288af07c20ef4860c12f1e813e8e1da87f9115a22ac77b865f082a0b2c1628fa30ff22ed43fd8bb321471b843dc4fa390d221b43c885a90ade1ef27a1c3b51e9a427c6f18f432146197c7d187df17613e8e45783e11e522664640909f0f860ca455f8fa31765401e25486fe9f471f0c3ec8fa30dfe12a480350919faa3ca41f090a5115d3d0e1da88ad07c23ca44c98cff1dfd378e0f881ff1bc6)) (q (ReplayFast.packedGroup 6 0xf9c44d87c30f8a2fb43dc9073202d44ee1f38329072644dc4c98d15135229b41de8c4d0322191486f513997a20f9c5948aa9065229d45398fd51a6a26ac626889b077a0eec88986450ca2194c3e187c505222f7c48b8f8117da44b64b089890db631543df85211ace07c41aa80dd0b9a04ec4a4808303b7076c14950e383fe438c4b2505b9f0226241f3832920b543e63e58834a1db23b45d74d2b9ad622f40f9819105c6334a297c0bb07c614bc6958b690c9631345308cff084e22f48768b7311ee2d92876c7f916d21fec5b886e1224a40f284acd35134134ae29783e701760ca41f18427220234ac47b8bab0c9631345338a611d0226a467f83bd117e35ac45e819121f22c648724d2ba2020f9c1948d2b21da19e433b90950c9631345338a611a6a3a0467f88bd21f2439459285bb070e378a87cc03900760e0a872c32914c226a41dd82e3077a299c7ea912f011224cc617898912c243942da90c9027607cc86c5095a20242545e750ed87ce0ca445f8a7514e629e47ea8d35135628448978c4d1fc6226c1de83bb222643e4326864b1f2e1f0c148893117ae253c3e28bd30db631543df85211ace07c48764d678e221c5c3c584b89a5744041f383291a5622fc6b3864b226e43be6d68c4c9acf0e4c896832921de44045508ae51acd34ae1c9912d065243bc1f38a7514e63f5469a89ab225e330c8158c4d077a0eec0f9864d1a5544de1c98e32a26b36b41a8512d8be22c8287ccb210c9644b282dccc321f2416a789c805098e3c4c6dc51339a6a378a898c3070f9a20da897c02700520d52896c0a701461ac2851c2910ff2200c14989891f02428c5984f99814e3e62893cf8103fe443651787d2a1b71dcc447452f81760f8c2978b7711da2d92496c129025605dc0e5452f81760f8c86d8bdb17722af45808329224e2fa433985b10c76443453a8a7314f217c44a489c314222d7489186130c2a17b41d58137026a2f2c297892ca24f449c53a8e7b225a19bc2dd910511ee30342f184c309aa301c3aa87fb21f944b62f88b5d220a44ac80f8c06a2570eac56d512791ee3034774866f0b76178c61d87fb180e135488251258efe367a882c5ed1795436e47688e921b60ca45d58bad15322b7433985b10c76443453a8a7314f225244e18a110be21b2c89186130c2a17b42898137026a2ea42978bb10fbe1e2c80b87bea1b7436c5da8a751d020ca45d591050cde16ec2f2842701ee0e1c1be510594ee3b7453a8e7b14e60ca42139125070a449c824838515ba2a64270910515b6223c2c48bb30f162ec46d286cd1de608ac4fb85b3219244a64e884c8a24f1fec5d98adb209144968248a751d020ca480f837d06f62ecc890c0f7044e332288dc2271f79441644787470f161dfc41e8bb1176609546d250db976a3ba43378bab18761fec86d9048a1bb41245d550db976616ec61c50d58d9a2522821c5710b593bee7ac84c89bdf3bec31a492d98ce2ffa489d1210c5902ee05d89131259258e3eb870e925b2fcc1f38329084e2f646f7864b189a29844d48cff077a0eec45e892d117d244e05d83e712262aa45948b6d072a248c5f689630c0e2f4486d90dd085610a486a4963884e4412496c2e32085244e88380bb0bde109c8808913179d02ee1f180bb14ea35cc4968bf516da2fcc1ca88850ed62fc44788bae925b02ec4b18b75070e24b2881c71721d32b2c3df501795961c42496c0bb12c62f6459c8afd157230445ba8a79142229cc4e18a751faa0ca4815909b202e446c5f385b10c7617c44fb86130c2a1b2c2898137026a14bc5fe87df0f7e2b2c38885ed179224b43ba8c04a02f02ec53a896317b22dd474083290bda2f2480b842721d20dea80bc5bb202d258e4b1905d8bde2f6a4b1ca751ae6440c1ca85ef20b924b653c8a1114e6270c53a89f72246185449686d50da604dc09a89630d61405e80b9050a2471904891501781ee405a891c1330c2914ce30a85330c3544860d28634836306c44998966a23b1ba444050e98462301283fd01d17c51b5e19486d6a0b743a41e040bb81762fd45f98ee917a20f8c88e8bdf16da41fc5f685b1072a0ca42f98bc120b622145288a4f13ee311c3658427117a1fe488f8bef0e460dea88fc7751b3d44763378bd10be616ec5e08c3b175e23c45f887fb18722fba05dc0bb1dd2446e33990e7979e17bc5f34e1b8fbe22ca36bc3e5148902ee1f18ee92236439c33b86790652386c5ed8b2115ca2f641ca8427187641745288a4f1b16311c7a1837d1f7a3f7c0038009016602ec1188c2f06a627dc0ff86d69c3719bc2f78c11187616ec5db88f118161fec60285ed1c36178a873c5f121cd38ee19483e51c75446e8818b74a233295c646872ca22f000c149511585260f0a889c3e911360acc1dd5111885610a46174ac98fa22b22812c32f202d0f8e1f19024a21f17f45a34c4b8eb208c46258884a21b19cc774510b8a8616a2832c5bb065e378a448cb13002a006400b8a4687c70f8c4489064a0f315fc415506596f22f748328bf6912322441f1910b070e41e27cbc64b1f2d41e644883e320f2442e5b68b6b2213109c880510796da440e2f78b68a0f322441f19103084e44145e88bdf06520f9c3228c4d20f2299a882cbdf17e60ca45e886450b6231345338a611ae6252467f88850d9622f42f987470eb2) (ReplayFast.packedGroup 6 0x45927fbc66f065242b45578aa3154e16ec25486591fee1f0c8405183806e00ec578918183fe09728b2c3950ed62b9c52b8d4f1eae29446c59063065233946c38bd315ca248c61783e518ba1f1c2539080a15b19bc2f99165215a2f3a8bfc3291b1633946c38ae117862ef40ff906f06a6417c54389f6a2fb19bc8b28e3aa2f7029c052883ca2f310a48bbc803117935163f98d449eaf3c2c0ff8b2c9e9b09547a6838717923d6c5fe81ff0eda2ce457e8ab917b23d5c53a8ee31faa41bc5438cb8a2e317cc5e14e3b9c761b6c8bb491da2ca02ac057891d0d9145566058ef9978e31662f98bd6950f1b3c3688c5887c74554173825507c619bc5438ef915762cec8bc8c10a15b19648564f5b96762aec71d4ef98cde09541ca8ae714a2293c6c58cff1eb6109c45e87f90ff6301c3708ef916ba0714363911f09aa166c2d085e30b7616f42958af29eb70e545738a511b16418c1948ce514ae353c6c3876b09c209547ad909b22e245ec0ff906f1e160d4c62e80e120be24a44fb804d0d9e1b4412e803b18b145ee3378aaf165e45e665391759ff224ec2068f3ea2e30e545738a5104aa3d6c194866f076a45c42d889f70d9645948ba9177806200cc83651759c7609528b9c5b10652037409b893ea2e3446c71d9165815602bc363511b994e003c55386590b7645bc31881bd02a13d6e1ca866f1eb6248c1f08b231546329c49d4f5b97a62c8c5518e3a950f19bc6058c0d166e2adc1ca8ca71eb629444428765150e2fea7adc395156a2be427083291b0e362c8318bd71eb62fec0ff876506a62214070905f01ba295c527890f1a9e24a44c6804d04c2097416c830a9eb72adc59b8e3a87c70b9c88d9167065209541da83e31e9a2aec59d8b5b038a3d6c53a8ee31faa2f648b78be70b6245944a4516f8cb21a0436151659c7645928b6c59100ca2792321c61b0c2604dc0998643189d459659c8afd15722ff470e81ff0d9e1b44837838718b1436619483e521b13166194902b21360d4c62c8e38a0df12ac3e390809e9b0e547a68ae69c77337c2078a8687c70ca41c983e3084e22fc53a8fd517b2038489b835307c207fc66f8bfc87c70e4c194876b15ce294452b8a4f1b0e362c6a78cff117e22ec3fc87fb10020f8c71d85f717a538ee8b2906f226d0f8e1c98e3b0652339481581ff1e160d4c0708ae522220f8c805511b98160e5421388bf14ea3a046b988850e8e1d643b28c0317f61b6426a911b0e85447e36c911ea2c306f423c42e784aa4584173916b976e45a65d491158be62eaa173c32911e62c0459e8c1120ca2f2c1ca8a51149e362c4d58c4719fe40ac8b385ff084e0df47de8c3b045235ac0ca82e701123d0c4c480b92229459e8328f4d9e9a293a8b0c25522c245568aa8395176d45565da842722d21fe43fd9167149e311c8aa8bb2a2d322f453a8d7322cf2b9c5db4d2b877a34ac1dd5165a28e2f528b1c5f717ad45864798c11181a41941ca8a4f188e33fc21388bd0ff21fec60391558dc2135488d87449df30e54194911f17b62ffc0708ef8a2a720f41f0830108e545462fb8bdaa24303845ed5065982230341ca8ae687c707fc3e383530df2035c4b2425587c6379c8a8825511ee2df212ad1551bce2e445888ad515222e145b08b8b224219bc33986790cee2e0c2dd915316fe1db42c784271dbe24e48b08a6714d2298469a8e811dba33fc45e87f90ff62e2437085fb168e41942f185e5065e136c26e80f7020604041c18891148e09541528d5b107d3b7e40183051dbd45868ac915d1c72457e32687cb11314576327915b87d622728a9c5e3098613545c487550ff6109c8a95121a2aa379c5c5915117222e145b091210bda2e028acc3e922af1f3444d512196fe109c45f8a7514ee3b8c7408e7b1dba45748ac9121171208c4127915b22ad44861978adb070a44848ad424f9b4a1f141278cb6a2b3109c45f8a751d021d1c3aa876117122e1c36c915922b6089c66b515d8ff21fec5c486e10efe1cfc1138adb22b70e147de51598ec2455e6338b86946f097c12e82b50615202651b8808a2ab379c1f18b8f22a223b45be4edf9dbe22f28a9c8bd14ea39ec87e5121a2420df28a8cde7170a2e348a7c5ef170145361188fbca2931b541158728a28f1b843ef8775202e1ee289ec4910a8a12ea7aac9c718ba07f47aa50e38bf22dfa6f3c3e3065202ec5608b0516822de489e83e72286304c8a48393177623dc6079147180207fc3b087c51136299c5348ee312f63f5476e8d0321021be41aa8c090d961b3c3688bdd095212ac87180e301ba2f3449489110efe01344989131060e1fe46f3825aa29717b45fb4e9f9d3e1ac28a4cb7917ee451c600914915c5451e5fb9147229334545368c4d0c962f728a3cb792286304c1f38bf706522f7489b8b5f0bda2f34813d02718cd451650886b0a28744e45fb513d81760f8c60a913f227945062f68bcca27f23b45dd513d817644ee5fb8c13227317bc5ee4feb8db63fac36d87170e2221243c38c29097143b605980fca1cb1b34604452f85b6097a05dc3e3017614bc87288f7175d439629783e3017643b45fa83e716da2ca45548aed0652240c5f8842717a244e445f8d6b117a200c89d8b53075644f45338a611faa26a41de8191185e43942d8894921c62fb4839888ea27b1fec5f786e10ff2))) (q (q (ReplayFast.packedGroup 6 0x287e4418329143d27a65818b2d13d22cc46708ce991f22c6253dc1f11d7127a63aa87fb13d245ea536c3e706521a8c5368a7b154f299c5308fd51d0226a467f8cc320560eec1de917903e606441498989011200e41be4a7ba1ea2b9453d4a6d8cf635ac6c790f4945f23e47fd47d385be109c59a8ab515f22f5c1c383e7065229b41f38329189a226c328865319d23e0462e8a2f0fa62b8c4c989a919fe0eec1de88bd1ad606441718c2e94db299c5308fd5135233fc661902b1a550b7e1f3832914da109c45f8a7514e629dc7ea8d3513563b748978c4d113645641dd83bd0f861f2c3e28163154e0e1c16f4aa780f201ec03e8b19165a23e480f8ce1206d0b7e7ea832907ce0d4466181f303e2058c897897b0d46245c7c08c5d12a226244f182930106021c401830505be41dc322860f154e25243658f170e8e20f412f80490b213c5e388888911f22ec2669c7c5107d2a1e369894894db0f9c1948ab5166a109c45f8a7514e634d44d58c4d1136444c1de838702c615047c08a2f1faa2b8c3e94253921e09545438387084e094c5368b3915fa2ae41f383291e2e19ec33e8a7b14ce29847ea89a919fe330c81583bb22f207cc6694a7b8cfa19ec1f38329189a456430686470c920ef462e89af185e29ec8bc4f1784a629b459c8afd15723c5c530909d17b13c5e1298a6d16722bf455c83e706521a8c626889b21ea1f2c329909d132641640c88195077a3c5c4d6505987ce0ca4870907720b245e284ec3e7065226a467f83bd22f235ac0c890dea0b71f1441a4a6d87ce0ca41ca876b15ce294452b8a4f1a6a362c4d58edd19fe313444d9159225e0d3c8bc86d70f861f2c0f98a6d077622f43fd90a294db1b5c19483e7225e22e48bd8e3920b6260430690d284a7302c1ca8b35156a2be41f383290d46109c12989931a2a26a467f8a6d07760ef445e8c4d05c6064430690e121e9094e6058427166a2be45eb839507ce0ca41a7825307ce0e54194835101ba44dc45e8d6b221a31345338e81213944361ca90bb86520f9c857c5d306a141962a08e139f024432543c90f07ce0ca412a86a3150e109c45f8a7514e625ec7ea8d731a6a26ac626889b22b20eec1de87c30f960e1c7094edfa0ca2f9a709c16306520f9c89783b519860d4457381f103e62ce47098c5d1c72245c36d89e31302254438882930e8e020c04383051dbe0b7c83b859104be19140248aa6a0cb19145ec504f81c22f627d1c6470c92402a7a6ca611382184a764c9af14d937ee3b58ae719da097a553c1370266039a543cc0b1f460e5466184271dd2094e53a8e811ae63ef41298884921f0954173890f16ee2d944758f4c921f0b9c12a8a87154e2ee45da88eb0cde0ca41da8dfb1bba3b244cc8993133632044e08cff22f22a6458c8add175a413c33d867d176230bc0ff876113b62eac2d8906f121e251c0049173026e1b3428a80f7176618642f4900109ba18e435f88ab0fca16aa827c8eb19c20ed43378dfb1bba3b244c98cff20a62eca764cbad0cf619f48278bab0b620ca46728b1915ba2ec40ff876122fe0d4c4a98c2f2222038406e80fd1d9245e2827c8eb19c22ecc3fd84271d0537ee32c86c3115622bc0bc82d308292a9e47c8aa7181a37ec5ff81ff0ec22ffc55e8b3d160223e41948ffb111a2d741c2842722420d4c4cc89931b1632046238cff1bc60df48bc8d6b0b5e065407c8c2f121e2f6a7adc4f7091e12ea6fdcce1180e109c1c390ae954f37ec1c3832921722a9c53a8fd5209d2a9e19488f9110642e42138a1f123a45e46b58f5b03fe1d84553867d209e26644c98c811a9e311c785918306fa30bc1f288f9154642ac2d880f9121d413e47c891d1eb607fc1a983e5216a2a8a553cf5b03fe0ca43518aa71332264c6a78c471e16460c1be819514152a9e7ad8aa703fe0f847944aa787ca22bc32c8aa69eb72abc1f24dfb91f23d6a543c2e704aa2a1c5dc8a9b11d60ed448e8dfb176207fc77f8a75070e3f5479483e11276198c4574ff78d861b242b985aa9bf723ac375904f11112a1e17382551fee2a1c6fd8bff03fe23e419483871dd229d47ea8353111a0eac8908b5c9bf723e4213838721762222543d065217237ec83288f91dd229d4543891d07c92a1e54f8aaf03fe2a1453f80231faa3b8c551906f19720e1c54350b991f238ee71d87df1dc222aa832c8f92002247485c83e49fef23e46068f5b966e2adc1f242e785ce2d941738b7704aa23cc7a6ca8f161e0f967fc866322e90f8e3468689212d0b9e1f1916b07c60b9c194825522aa0f9460890651796459c1ca8a4f0cde311c2ff8b5d038a1b0c363854d084e0df42d580f70ae217a21f2c2551e9a3fdc1c38bd91eb62ff43d18bc909520ca43b68b3915fa2cec55d8ab90cde45945f3867d0b62461433d91871332264c64089a919fe251c837908122f222f436887c9185e402c4c183e50266434a8c3c1ff16722bf455c832906a645fc0708c2f22222d6c76f81c50b0a1b1a8c2c1ff16722bf455c87f90ada1fec4018c050dc21cfc1138c2f22fe26646408d4f210220c412c517f83fe0ca4815909b06a6317406e906f12ca45f66408944a2cb19647fc50ad9dba20d27fbc3950ed62b9c52b8d4f22fa3d5c5278cff14a245fc61d839515ce29443b58a4f19fe45e44d58d87117215b47fb867d0be6) (ReplayFast.packedGroup 6 0x3f7c45e51cb8026004400791caa39f0a9c3dc51cd80260044007864b14c9472e0e58a4d239317bc53251c5a38a2a6a8e3c5cb13ed175e2eb8352a38b004c008800f03962934019802f005a2a8c2f985f70bde29245458aab0b4e14240e281252387178436351c18e8e396e72d8aaea37f169c2884e538eca07fc7298884a37706ac0d283daa35b069c09150b58bee290a0e5d0b5002600440078a5f03963c8c56141cb83962a4c19b8a97001e004400990b515f6297c2058a5d07c22a8c8d28aab0c96227453089a919fe01bc036866d10fe3ba47a7866f0ce604bc3188a08a34317d454f50b583962a4c1cf8a9a8397004c008800f216a29748d088e911da23ac8dd8a8b0396221c82191ad153d072e036802f005a072a8d6caa3001e004400990b514ba468447591aca37b1b3c368890aa3772a8c0078011002642d452e91a111d617c45554aa783fe2a9a8d0c889234246ec54f51b7875a22328d0c00f0022004c85a8a5d0f161e5c3bf888d155e285451981ff2342288c68187c3235f22b48c68a9aa3430e1455183251a2a0d4c07090ab153542d655183250026004400791af0e8e46848db8a490f161e5c3bf8791155e2854519802103fe093c3e28cb71586288c68a8a5f06a6238485a51b7954646ec8db91aca3772a8c0098011001e297c2fa90aa9e5f3cbc84051b9944a179a6d1c87f0d16368a8dbc8f9153546d63fd8f64a3631a7c34e8439013946861c291af00260044007888d23622a2c1c38a5f151e434c47b878d0f022b0c8d08020a3630e4c8d88a8f0f1a2aba8d8c0130022003c1c98a5f151e238447b87811586467e8cf8020a35f21f472d8aaf154600cc01680130022003c8d7850d111e130c26a8a33236a03848d88a8aa36b1b340098011001e46d450a8cc183fe1d3c66051b587522a6a8d7d1af153d46ce36786d1189d46c61d58a9aa35f2a8c0098011001e297c69991ad8bda2aaa8d5c77f156546a639e91a78e86208412151a591f236328d1c78123432abc8cfc24f1465072e09681290336072a821c033005a01bc28690430a2146761188a14a337208c04e51998f8a00828cbc4ab094a313a8cac7c30f8a1c5c5575193928e29828c8c81f1e69463e0d18440a31b0044007840b07f60d028c5c825119946260cf81caa30f1f8c3f08076a30b1e4428851838822104c03b4cbb915a22ac20884131975379645688ab0e2206046f2517f934e21e28bac1470c6945ce0ba83dca2d70f6416283dea2cf0c9c3a486cd1a0608c450c8cbd188e1ca41bf916586f6064c4dd5155906a33dc442512f84321c42896cd8714753d562c88f5513c544867718fd5222f1be4886c875069d43d625485b121c345f437b4e0384321f8c3f0836706d605f403b4df99656005c00a8a549b831b441958948938f1b846fc492f87da1f4444d46a78da20cac4fb424f8f8a1b343a487fb049e22ec49787271bc2380c5138e7b005614f46c38d35147a32dc44d917b106a05b415d80650ac21a9c4f284ef0b2124be3fd824f11761d2436687c5125e15a46e08a3d14763b8c69a86f711321204894853d138e17442564ead807a43826e0c7fb049e22ec2b4892f007a22f475681970e921b343e2917b106a24e448c89e113aa370437b8c8114d2226429c86a70b2137062b484810991093e3fd87490d9a1f1453a8a7314ee3b8c73d8d351dba32dc37b8cef1b4a093c44c889b22f620dc15d853d05b205b462d492f8ff61d2436687c51b8222ec53a8a771dc63b7449786f69b831fec6e087fb0e921f1487a84e9106943d601e87fb0e921b343e28a3d147628e47718d3519fe32dc37b8cef1132226c45e82bb094e05b475690e198ba428a6e0c74922f628f47718dc116413ab63fd87490f8a0b9416d8da51d5a20da6d1cda30bc5437e623894706fa0dec36980f901f630ca6dfc39d1b7d434e4708ffaa177239c7f450af8342041a851c569213b065c617505986fa0b941bf4f3590fa3cd2815c7651109407e00b80190081405e0e2812c9e2f19ec6dc4eb98bea2f22491c395124537262ff8bbc9a571e1c6e44ccf8f8622aa553c3531a0e43ea536c5a50d91287e2d8861493d32944442490f863621b2458c1c508ed0b7e3ec88b084a7243c0408b73084e2b445468b0d07ce0ca45b4825316ea0b7c45f9179117a35ac3fc87fb16e227a45338a611faa26a41dd83bd032224cc0448c2f12c226248758cc306aa43641c280dd027616c44a4896521b62dba4f4c6e107ce226c3e187c516de1ee43b9901685bf2a3458683e7065229d45398fd51a6a26ac626889b22b20eec1de86450ca2194c3e187c505222dac48b8f81225a2dba129cb6915a22c341f3832905be27a45338a611faa35cc4d48cff07760ef48bc8d6b032230bc4b6825293d32b445468b0d07ce0ca462691590ca2194c62e89e91faa3efc85749e9935a29d41de91791ad6064461747d3999e0d4216fcb69151a2c341f38329117e29d45398fd51ae634d44d58c4d22b20eec32886531f0225c4129cfbf183e0d3c0e882af040907563ae8b6e810b07541024081921e095412982df0fa6109c1c389e914da287c1f3832901022a9c5368a1f1a56264c0424d2b989a194c8ac86511f0226241f38645065226a467f909d077645e488b408594da42ec6264081810a0204043867b21c129b650f89e914d9)) (q (ReplayFast.packedGroup 6 0x3c2e98a6495f700bc01690168f6700bc016838507124752171c36515862a5c213832f150a29fc0098011001e2aac3d98a4722020f9c6f391cd189a38a45338a611faa3a0467f89a91fb235ac1de83bb05c630bc4ae8c5315760ea457d8389215623dc4478c612346008257dc35106fa057c87f47b3813a00bc0098011001e00c4233836b149a0e742fe8a4286cb1ecc8d8800f0022004c1b28afb149a39dc4738c769cef0d944664e07934e0dfa57dc8e111991ece1b288cb0022003c00987b3148e23844728a4d004239dc703888514a2293c69a8d8b1356311c57d88d298ef2aac629c0130022003c8e44afb8026004400788db14ba239c5558327150a00b40118031084210dc22b845b06f60df454b822707ce31348ae8287077a193431f8a15031a41da3d9c09d005e00c41b5836d0f66112c4684365a31a0d94549843b0d3e1ecc4674a8f922e26d41f847b3813a00bc018836b08c60db21b2c0130022003c8c68365151e293421d8099006601bc0188327071642ec34f8aab119e236c4728a5d004216b463b888514a2293c69a87b318a6251c61688990d962bea3d9c09d0026004400785bb239a3134509814d0f6531de019802d0026004400787470ea21da45598c771491381e3a3803300621d743a88e069cb738145594a8f8876238479b4467813a00bc0188e5a86cb1fe48c681850d3e16bc21d8097013a004c008800f119e2394010881d1466092c1b28dcd155d0d963a4887710e629fc00980110046003c47388db11c22aac52e8a4d0f8a354c5478365148e0e2c60f8c2d22aa294452b8a4f0c9e34d476e8c47125e20dc7e68f9886cb0274017802d00620e6c1b28467050d4636412919aa12722144a38a4e9aa708c41c78d5315cd3f5e04e802f0062102c1b64fa78be62a8a73bc09d070a0e2c73b8a929cb70e7c1b54d0187ea0f5a57dcfa7155d24fe178832087ab10ac7eb41cb91b2232a04ec3d5064a475c8e08a4f188e02741be80f701b321fc2f2409d87aa027421080d91586072c46740d980260044007842d084e10bc52f8a13066e291c53280130022003c8eb91c114a2362c6c38a4f013a4714010887d150a29fc0198031127e200461789391cb6004c008800f01b247140108325150a29fc0118d0112ca1f243e389471c72432407181f906a524fe04e918d127e424c456493f8026004400791d72382293c67f88bb15f602748c68a571dba29446c3893f238a00845428a7f0f86228c41a855f185e34048d7ccdf155d2bee04e918d0026004400791d72382293c67f8a511b0e47140108a8514fe22bc4598aa311e61f0c5558afb1a0230bc8cac8010cee22ea57dcafb0139340606c893f064a29fc0118d0087ab004c008800f013a0f5452f909391e6474a680c965128e1be40fc90c887ab19bc8eb91c1149e33fc1ea8ac3117e004c008800f013a471401091d72382293c1ea8ac321261f7c55787c314a2361c06c893f064a2a1453f8023085a109c2178a13066e291c6808801185e24f44b289470df21bdc24281f9122134061ea8ac30cde475c68091c0a12746bc04e446d87920aaa1eac68b23a5072e46c91d2813b474c0078013002229748e58a13066e291c0e58a4d07162a8c8e280212382293c67f8a511a6a46545428a7f0046226444d8a5f02da194432283ed18ba28248ed8ac3013a19bc45d88bf100620042178c2e813b003c00980112396284c0e58a4d232a0cdc523838b2382294469a8aa311321914504863910fe18c4316814d0a4e02740088013001e072c52691c5004246548e58a13066e291c1c591c114a234d452f91dd038a424c44c863915461914504887f0c620f541e88a4f188e24fc192802f005a04b409286c108da03dc2c2837f22aa089c3fc82fea3bb003c009801123b9424e00780130022472c5098337148e072c526838b232a47045288d35113218e48498a5ea3bf0c4417f5093a1261b0c0e28a8aa3b710dc4738685119d472e8eb91cb14ce35cc8e051cba3ae472c55583b5232a004c008800f10fe01b444c863914be2a8c3228a0923b62b0c4738685119e18c421d8150a3af472c55580110026003c8eb8a5ea3bb424c52151d991e622ba849c0130022003c0e58a4d0bee299206cc0130022003c0e58a4d005e00b406c83850722297c54591cb025a071455540d981b203e454580f7005e00b48e98125038a2a6a72dd06d155d036606c91c10026004400781cb149a472c5558aa3064a21f4019802f005a00c45288a4f1b16311c1be837f084217dc2f98a8b14923fa4561842714be284c0e28337025a291c1d380dd142a0d4c0ff8231155e2acc3ba8714927f004c008800f238a00840e58a4d10fa1d1c3ae8e5a81b32a6c8e58aab0026004400788f314ba47648e08a5114b234d48ca8899113618e41f08aa301b21914504868110fe2a8c2da83250c6204bc849893ea3b7004c008800f2382294469a919511322a8c328889b02da293c6238cff135647140108325150a29fc011842722263ba48bc8d6b06fa31740ca8c2ea32b004c008800f238a008443e8033006246528e0c0130022003c8e280210396293443e8885183e47028ecc00f0022004c8ebc1cb149a00bc01683850722475680b8a8a95f7386c55740d981ba03645498a8b073a2bea8e9d1cb155547168e291cb155623ec54d51d1885a) (q (ReplayFast.packedGroup 6 0x468c45791af233d46c63fc87fb15ee28ca8d7c8db14bd468e00789ff0fce3cfc8cd519d8bde2952504c00f13fe310420987d900421f7c50b87e50fce1f0c0228093007e02548d188d5115e3cfc635817f14ca12fc2d68a091c2a16c48d58325066e3cd43fc881d14661b343a490f513ee2924513850b0e521e5c8ce51ab86d20db41d1821ea347003c4ff8c41233f467c52f51a190fe3c260078f08a33f003c20980910126467c526839f11da22bc0bd817f08ee0da419b8448a33f27fc1f2919ba39229528c6c6e10e890f9600783e483af075c11c515791b222aa88dc22f21221ca21f2c8f307c944060fc832b06a543be8778cc2a1af1b8441091cea16f2114362506d8d2e1792821c4df0bd53dee33e88be86af0fbc06f83569cef093c0104e7391e6394272dc47708e6218c47e44a189421b3c37d4e2f8b3e219a2cac5610b293466470888a98ef23b44454c538c5a2bee2c087b69587208c34c88d2831706240c588be9577234c42488ce848b0bec1224ab7838a11ca559c32d13ed2abe0de86c0955717cc5324aa38db641b254fc68b1a312a6e19885b513ed2a4e2f88a429517191444e4a8591ea36523a0c6e10e8127162c7883c8f670f841ec47018c963132233c5ef14990d962f08508821b25bc102409d8ad21c9a037c2a70f8101b63fc88bc80670bf42234031854e10f41ef402d83f6435a011c8bf1ad6282a009c793075d004644688890f1a0eba007ca9b002600440078031021a008c55d8a63148e0c9c0168a5d07f623b401987b3154639442338a09148616c4070888d1cee0ea44a38a1513260d4c0ff91ae806704340078011002600b452e83fb00462aec47688af184a00c45318a471ff6290c1c487c3064e02740368013002201bc0078aa30cce03842dd888d111222041d487470e021b2c50a8aaf03fe38bc1a9402d8022003c0098a6500462aec1b28ac30026003c0088a8b149200cc0168a85155e271452185f115562a4c2868afb09aa467a549c0130022003c3c8877f233d2a16019802d00621e2c38c8d3315092a2e2f685f51556119c5454a858a22222442d9042938b0eac0098011001e119c17180212086093c8d542e391ee1e44449402fa26a226a011c10d013a00bc018802315260fd41b640c184861d12011c365158604340098011001e0b8c50a80c1155e27140118a5c94ff0f8431c889c80470e2c1938a8514fe00cc00980110046003c0188ab7110a294452b8a4f1a6a3b7467f8c472172314c5598e050db21dd43b88717153e00843e18fd71132226c1f78c7710023f7c6178c5d0ca22992629c38b156e22145278c4719fe295c6468a511a6a0c9c542803300260044011800f006208c41bd842d0db61c5c3e187d71132226c01083ef07da1fec8aa88bb0e5a14e47564ab7806600c43a387591cb527160098011001e28540608aaf216e00cc01890c281830ed40098011001e030452e83fb156e27844d8800f0022004c52e81ff0eca0e2c193888514a2295c5278d871b163b746a78cff06a60d3c0b483f300c60adc15f82611ca642043678c53155617e44e28927009a03842564c538026004400786a311e639cc010883f0ac213c42c84ab7801e004400981ff0eca0e2c1938a7f004622145288d8b06a60d3c55b8e530da21b3c48580dd14c92ade0b4800f0022004c52e8a8500461f0c15f83f3136e3e043e38ab714b723c445640c183fe1d941c58327076a2a14011888514a2295c5278a5b1b0e34d46c58d4f19fe311c4978353069e0fbc85a8c5d1c7224c44c6895b1f9242e462980e101ae04e406088731ca61bec3e28485095a3dec7e6830aa17310bc1be8195117d42d63e790811f4f14f444c4c5398a63e9a855c0b502713e9e1c58c2d156e004c008800f1f4e47245554fa79516071447d8fa72169314e1c581ff064e1d944428a511b16314c1a940c1864e29fc01189f70d4e1b3c48580f901ae03027ebc3ed22ad379e21780fb06f931de3b48a8514fe008c45d88bd106a065c21685870b16317a57dc033005a46fa171c0130022003c1718de6952f23c473949b58ce622fc30a8421025e0f62173c3f3122e26d2171c3a715f631da086c365152e043417182e69f4f00cc017802d0026004400785f321720492173d0ab15162b0c0098011001e293452e8fd7148e42d42f78aab038a23cc017802d025a04941d382e7006600b40098011001e3e9c85cca490b4e470c28450b58022003c0098a64a1572a8c0078011002617dc52642e3801e0044009810d14ba0d9456182e3155642ac2f88a64a157003c0088013021a297447690aa85c72a5c213832f05c6004400780131fae291c55187b311da119c5218e7713ee26841be837b01ee089c44685f50752292450a8cc9046228ca73bcaa30022003c0098467148623b485c8aaf0d9a2acc80091a088cf0eac57d42e3954623b40098011001e16c450486812235043654b836505c604345498e7708ce2aea73bc365021a39dc54950778ca2226273bc09d005e004c008800f00620dac1ce8de7a16a2a8a086cac3084e0cbc5428a7f00460f9c3d9810d06a2264c7ea8cff188e26a453388bd1dd235ac1be8fdf077a444c626889b032a24e42a081631c7104361f38427065e2a1453f8c53189a38a45338a611d0233fc4d4837d1ad60ef4059810d031a3d0a629c0130022) (ReplayFast.packedGroup 6 0x3d42772c28f051a077c1114e91892e137a732c5bf11012c9e5918ac79676019c9144a839646019c2f88b2a923b200c41e453384960a1a033c067164502a63e18c8a813f19243238c5c80d320ac3dc406780ce2c6c7758b3f24722d0c03480af01560234045808f123a23e447d8b3b166e3b842f986c11dca2c7c3378b271d2219142d8809f0152279c4f58cff14ce22ec91987f90ff62cbc88f8b32813f2b1c04f808d01162a0c0478385073a22144488a51149e0c9c69a89c319fe311c85c889d1fae184c45d921b07de40e2054c0af015602a4096812b01aa178473285d880cf2c6c7758b3f24722d0c03480af01560234045808f0ca248f444c8a6714c235cc67f89c1123a23e447d8b3b166e3b842f986c11dca2c7c3378b271d2222fc2d88533110a3ba4210812f070a2c5c61e8066a47b3bac59f8b1b0f962cdc47d891ca477194c44e4067815602a4033812d0256030c0795239815e02ac770868b0d8148de387871704fa1e82896c6131132144c89652358ee6222a73fc5c1110139c64018e6b885a22f2642c5c3190901ae109836c80d32c2c7758b3f00d202bc05580a9011a022c047806b1dc239ac59d891d0d82237c47a866f0d022d0c59b8b270c8a39fc59785f5163e39c43c58b33105614443fd84b3117614ac5398d35113244b63e187b69cff247447a8b37225a2ccc7388e7ea4673bac59f8ee101560234045808f23aa3b9459b8b2724631f14746522f90fe16fc916c0f106d948ae2af856d10693bae775891ca44714a43164f0589262202772c0af01561a0436049ff8b86351a034c6db165e01ac7869223167e3b840348f051656247434588ef16862cdc4ff8ee4a4330dac0618e5c80d301a459d8b231dc202bc0559218a45317bc59552198bde4862913c49909bd488e7709222a44b053c1ee5223a44a02ac05786c1244548969128ee5963e01a47725225a44a2d0c05586e10db62ccc597824f166e488c8ea8b1a9ae308c46b852258d16488e5958f0580d23c1459d4e978f8a112c37b4e8d8c8a22626e9ce7b0e4d01a65918069015e02a403586db1e1a374c59b88f5230a3a345954dd38db62cbc0348dd3163e3a5c2f68b2b225b23ac46f8b3f049e2d0a6e9c06b0db63c3459780691dc227fc5a18b1391c22c6a4ffc9ff1ba6323453b8b129e1b125425f4dd3815e02a428885090e66130c53e8b3296273c3445d49ff90f602bc055808d0116023c33786c11656178c2f2867309322c9c31886e9019627fa3d2c14f0c6901a636d8b23165e023c046808b111222343d28b371dc22c4c59f88ab0f8601a45a18f0d00d61b84911889116661b9c48e8b2b0e8e1b2c05780a9097e38dc58f87970a122c3c2618d031ba629f271bc58f095220d489686f6962701a45a187a5166e2cbc1278e968f4b247459587a5111101a648e8b2b111201a459b87a58f222c7c398c5ed1645112e6408a69113101a636d888d00d2488c5894069965e01a43d28b3f123a2cac446838508962c3c1d68b0b0be22c8a225cb03162e2c6c05680ab1c6d01a63d28b3f111a2224563809f011a022c0348067011e112c46687310db62ccc59787c52446224420f841d07520ed48b38b0ea4470e7c58d444b889622323d2cee1115e223445587a5119a112e2258b1aa4430e1c55f521f815a02a41138231161e0ea43c9828ca43b3ee4121521b885a200c46052198d822caa90bc6fb10ea0d4a90ac7e1096a1edc2bf849ca4270c7443451db8eee476a908c40f1881483e2008f8ea41b0aa43df520786d60d9c0be9206a4170cdc1b383ff87fa0ffc03b520986721b7c1b583670e221c540be8553240f0b4c03b5205887a480e41288d2a2ef0b6c8bb52018f0234228ffc899113a1f2c1f58e38a3fb0e8c1d2805292d325a453c51fb8dbe1c5a8fcc555030201da81dc5b7207547de0b78152a3eb47d43318f3f1b5e100c45651f5915e22ac2028daea3e7310420988aea3e33b8c7ea910d0df547be2d386bea3db1df48f5c23f0e7d39163e78e44a3d310ec46751e791b620a421c88cca3cb23846a151e391e20c7443851e18672477619d91a09e6b0cec370833915ee0cdc79a85490922125c39e874504863b5c8edc77d0fed475e28f87bea3ab169c47d86c8a3a700ac01486fea39b1bbc8864ded884e30ec1bd87f91bd9290e5858017003200545214cbb86d6032472e400f801e32ea8c1c00f23050f8e00783e2a03f003c80f4d45801e35128c3c00f230d24ee007893a9c07003c7014de5801e37923fac00f0fe93ffe0078ffe9bfb003c6fe5097801e425a7fcc00f1ff13d4e0078f529f43003c7d04093801e024a7a4c00f1e91024600780908083003c0204095801e0252021c00f00850116007804495ef003c57b4fa9801e3ea2300c00f0c011fb600787ec9e7f003c79f4f5d801e3d72237c00f08dd39760078e5c9b5f003c6d74e01801e3802687c00f1a1d36160078d8498d7003c6354cb1801e32c2638c00f18e101de007807698cb003c6324c41801e3102634c00f18d1472e0c0817507b5459e1c39166a3931514295446d858a11b28e2c17302a1470e16287bea3830b0c15551b1801e46c28dfd19b149946be8d788ed149a23cc8cd51af8816282445641c982f607228d1c17502a5467e1c583271e8b3d14442509d8abe4272504c00f141229344ff8c410826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d41bf531384622fba988c6c30d8e15342d5530f8d163fa446582fd08824a1c0ce85e909f61b1a986c0670d163fa4465843f1436178c2f4930b8b7e041a984c8f51af10ffe03383fea60f060420d530585a60b441b7530381de0e7470b50b780ce31043dc43c780ce101420183c700ee31ac29086329087210c85b50f180ce006487853019ec220d297fc57b25fb16ec31b8cf50c5a4bee0ba927ca5f3030c083511b887a0f5c17b88d2932b06ac4ca4d91870e08c43a786cd03fe1bec50c8a23197a311c4bf8d1524361cac1bd837f223609641a783530ad6064c15b81691272364297bc87d0e86388417d82429183230497ace7d243502ae3fd80ab1b494bce3df87b705ee0aaa978c5f116914bbe0338017002a006450952eb8f6e4bac3de52ed80ce20347a487bd119a4bae37492e985ea0aaa973c0670cba197c8c1893aa5cb019c8f988aaa5c7019c4768ffea5c3019c3f48f5f1bc94b7e118875b0e5509c61d48270a5bb15dc24b852aa5b7019c29080770cb605043184cd78f06335a96cc33f067a291a96bc82911a549f60d0927ca5ab1b0c42d86c0a5a718dc968c3d30f7d4b3e17e82f50f714b363b8873ea5971dd439f52c9828e0f72963c2a10f714b163a58b88a58713442f152c18bee2e028f6c79523d94afe2e386faa57b150c2a787b6a57723ec90952b9838a1b1a95bc9811c7142ae30c8613032242aa95ac81911954ace3ca8870a56315e43db52af863611f2956c06710d2219c18d85a51e7e343c45a52ab820a0242954c1a701a50a06033828100a5442e2b7910aa54f29cc61d52a5884e0cbc1c152a381fe0242950c5ab0d7d4a7e12a8b7aa53b093c5c5529b80ce1ae40e1846f10d94a660af8ac4a52f08f4145529189524a4294ac427118727dc53988c2a52715f458d52918e9a3782947c32f16f54a368c98898a5172e845ce8b63173e2c5456c8d80a5132e740ff8b62a50f069c22052858c6e18b40ba8150a50701c4336528197421f145ce527f81c2491a93ec0cb02a1485603388cf242a232a93dcb9701c22d2280fc067002a407a93cd27917a93c963668f24a4f32fbc2f88b569f2f3e5c5e8864517bd49de08080f3025949d693986370c5a05d42a6866ca4e715bc2a185aca4e3106431b862d02ea1544336526f82061792936c17d083d49ae34e8d54a4d30eac23b526780ce005c00c801514b94996286850f0a9612fa90ac1a714354836028828ea3db014414651c185f60236033808ca15f3e5c44c4ded865e37b2040c24d0101094e45b825281770d0c05d45198dce1462334c06702e201da332c66500e619a27aac0a71ea9190e2d886429c6f1d7c71b4081916e0202599c75f1665354e3ac8d5284a70d0c1294feb8fae3faa05dc8b70175146628c92149ca70e5472941b1814606c2708c87d1c2140de5589036a0df1d848374f3b8b023cea7d4c87b1f512b263a78ac8a14b205c8f6509d814e4272851c03d21453d8e3728f62a12f1ba490642b3903a46320edc2b303b53c1e17990a49d2315dc748446d83d611b26ccc1e123812cee06590ae965f14342b885109657019c00b8015003228ca591c067002e005400c8a5e923f247c58fc067002a006400b8af69637019c6cc408d802e425a045c21d0e2d019e7838b3b16462c6c0338b2b011a022a398c3fb115d022e7838b3b01162cbc3988b1ea2531ff48945263865e0dfa930c4271f79497e1d28c66a4bb006c1098e5ca4b70f848cf52598d42178a92bc33d110149564708d8ca4a7035c1a9491da2ee2472928c1df0e85493e24d852a9aa301246a88e78a49b2b2c3dc524b8f0a3372924cc5d21392c7e6338b1ea48f0f9c017524581c20e241a85243874a223a920c3891cf148fe3c68d1aa47b19dc6dc523987420daa919c3e71135381e10c839b06cd346e1d6888e96870aec15b8258964f07a41214b13844e346a585c72d064e381c5164a8391ee4062045c08b16862c9c5898a828e63019c3988b2a95072c9c5418b0b24660eac58d5233911a2c9a90fc38703fe42046838f28a2cf299c44d511783c2087a770c927009a097a6c9cd930a113aa615487b899eb16ec67a4e87803603ca723cd871b16445a6c0c7c522cd333e40688e5086e233265fc3a31119323e46d8ce2967f007c25f4b37864e0dfa599c4a90c963a5a58bc8d511112c3e4c98c471f792b1e36881cf0df1261e40388bd05ca486a045cb2301162b1a057c37f1b020972056cffb020d022e0458b22815739f4460408f91ee35e2045c08b16663aa403385ed165502361d58e8681172c6c046808b011e02bc9198b3f130e22446478b370e9202ac1c283a907562c3c5858231064e07fc65f40ab991e2cdc3a488b700ce2cac047808d01162c6c9198b3f130e224447680af0d9a3b8405680ab08fa0fec58b888b04a61e5c58f8ccf1c6d323e047808d01162c6c9198b3f130e22444768e47015e22dc05680ab191e11ec23e83fb0891323e1c283a9161e487c193874f191e486a919c0af1636019c595808d0116023c127864b166e23dc9198385073e0ea41d58891161e2c2c19381ff243e1d3c65fce79197e486a919c0ad015611ec23e842107c23a6675388bc815f2c6c0338b2b015e02b43fc87fb166e23dc74c886ea453192c44c4f0780ce3c1a90dc6cd0e5140e60ef821e9ea31f2471c4eeb8462) (ReplayFast.packedGroup 6 0x10fc00b540da81a37baa19d351110937be00f801b286621ec38184bf083201cc6f7862ca86718bca1984f7259e005c0d592cf002e069c2f4543f97462e5c2fb8b48a87b02045c6543b9f7e2212a1ccb7918262e441ca8b791812312c609543791f621b29fcd3f917b950ce00f84bd09721b7c38580730a8a50cca1ac1ab034618caa19c01b002e2c6c0a882f50c6a21fc0f7542fa85e50c612a8ba4a85f09545d38b9d173e093c5d0542d82e2054257dc57915f5509e1948dbc8c5f149c3175419825204ac0bb80f2a6274c4c5b6462fa832509c36f8afb0c5d50ae68788b28c5f026400f801b0b7618bc0a88073097250a627b85e2a827504c5e95427a832026420c801b003e12fc039815100ea18cc2c092eaa84b1a64319542387464d2aa10cbff16022cf46038b77171e36461938d90a83f2d045828b79180230246c08b90a83b1b94440541b849207baa0cc527212d505e18b82d4a82b22cc45583fb1209504e3258beca8230d9c1b683a101e1503e1938c4aa81b106484b540b880a01daa04c54b097146c68d887fb0dc228ca86fc14702fa0f72841d0df128e10b484154078f86226273bce77142d501603b85211e914b261ff92c8a807069c0d083dea803301c3228be2a7ff01cc03a841ca7fb04b46308056a7f723ec95c4cfb8e96486c67d8884a7f317bc3408bf6a447170491153f78846109461753f584320e6c1b753f390f61b649f8c5e70bca15f491353ef8d1a1a249d1c017274529b647d8a6ca7db0c743be828ca7d710443f888aca7d301dc9ad9364a52f082c94b53e78b7616fc0ba8e1f02ae15549f2c547212d4f8e2d386c6a7c31e2498c53df866a251a9eec88106720cec02253db90fa0daa9d7c6d9047a4eba9ecc6d90e7a1d143bb8242a7af1e0c9e953d58b7e04142f553d38dc220746cf53d18db21ddc9e7c20d195d4f3619d8339276d4f2e10a836ea793040c80f512d9a6a270c89653c78db21ddc39f5005826640129e2c2f904854f0e08080d2a67b1b6499e53c196da1dac5f853bf943617a29dec3e724663b241de53bb86220a1a9dcc5290f6d4ede26d8044a76b4dfc9d58040a76717dc2f98b4ca76347043a153af8eee1d0a9d6c6e50e8a205440b8016a757136c3a253a98b561b229d3cd0f11694e96177886ca747005400c8a4aa74306a49cb539f8b0206ac17e8016a73b137400b938ea7374dfc3a253998e8a4e5e410881f203d4e5640a8817203d4e4e4b78930a72314a4979538f89b6137400a8044a71b1a749c2538b8ed62dc29c4c17f01e14e1e029850ea70b208c469538180e605dc9c05383883601cc0bc8181270316ac360537f8dca1b8c0204e5d9cba03c4038821ea6fb34d47d9537b85920c829bcc21306d54dde4138829203d4dd610d92070e2d4dce02b8128a5b71a1c96d537190220c4c435536f874e4db60e281269b3b3674358536b86760ce4525536985da0c824e5c55511da4da423c847502f60eac03b82c707b60f5c4e58199067e19640a953698aaa0b3403b91cb05d61f641905367875211d423b831702f601da0f6c7bd0f6e07b4155536581de0da29b1c8850bde17cc5f68bc326c60e3c5b75363870a2ec40288a89038a040c51580ef26c60c4418b901f00ee1344344859b0a121544360536380a22a2408081c5145603bc9b280f7116e0a1c113936308e60fd49528b9ca6cb08541058077142e168426684b10a114d8e0288a8902062c6c17c84d10b36112428782691b7d4d861c58884a6bf191430c535d90c6215416a535b8812101c03b53598c6218b40a3852100ed4d5e43d87c1159e3c1a9aac40312694d4e46c8fe8a6a30e445a5534f8f2234b29a6c76b22a94d2e10583669f4722bc45587ef2305027e5288a4f1a6a33fc8bc809f1f46200433d88ba9f4710ac8ac8fa3127247fa04fca4f19fe45e45288d3522b222fc6b5867d127230bc04f91fea6930a9400b5347919623340d5868f0872005a9a2c82911994d0e36088610d854d061ee81a302a54cfe1fc83f700ed4cf63ba891ea67710142018076a3eb23bc8fa5339855207ba51ac8bd1ad628d299bcc4111654cd61e992e8a667203c4088014a6634cc437386e914294cc63db87bf05ee203c878532f90f630e2908d21116de1d645fc52118e961d945b8406780ce48428fcc06723f147f603391fca40f019c903520b80ce482a8f9c06723e547d603391f4a413019c90443e580ce0f92007c067001d460e033918287c7019c1f14d4580ce35128c3c067230d24ee033893a9b47019c6d14e0380ce380a6f2c0671bc91fd603387f49fff019c7ff4dfd80ce37f27fcc0671ff13d4e0338f529f43019c7d04f4980ce3d2200bc067002d005603380148033019c00c4faf80ce3eba3f6c0670fd93cfe0338f3e9ebb019c7ae446f80ce11ba6d7c0671b5d38060338e009a1f019c6874d8580ce3612635c06718d532c60338cb080a7019c029405580ce015250dc067143501de033807698cb019c6324c4180ce3102634c06718d14cb615f8a8ea3470f741eb81a323454cae2d985b518654ca6033808d002a006400b80450e814c9e366874b0ded4c963ec87bca6471ad4332532186d6082c020531f859e088a98ec17302a54c6e168836ca13f019c00c909e9e67019c34c869b1e654c660338219225e1c542a99206a62f32f462392df262b)) (q (ReplayFast.packedGroup 6 0xce4ab3545b8b7618c4a2d85e8aad316ec04c95310d2e18c2280c6810a01559e19d8a5eaacb1e3c25b935b295a0954a2f943caac7557434395310c61558627b955f8d0220baaaec5270d0618b2a53c7b92382529c415555b877655660c7813a857320f415c8834a1ef0f0487b83bcaaaf00540a2952b00ed55566728a90996705cc65943b18762048aaa9c3b10672297aaa6c5bb2a995546038814501260aaaaa7d4792906549c00b554d8d2a18b4a149478aa974e4c1015549963e3d8c57b47d38fa62212aa3c6810c5955160618040a1cb16ec87255258d0e5492aa1c64b17dd55060a893490b0218caa93c7b705ee1efa977cc3b17394396977952721ca1e62a9fd53f0ff63ba45d0553f9dd22e7a872c4f72a1939de00a8e769d7f30048728ebe9cef499c59580171cee4e8aa9ec29b012654ee11d81eeaa732e2ca9bc38b06a154d600a92671656005c50b80210f8a4c9aa99cba518763052a98c0971056540aa97c097105554b65d08c4d171554ae412829b0f7154a63e29232aa4f1b844e48a29097e106403a87bf12264d2497955258c661b040cc8150aa47093c5da5521a4662e12a86ca292a194bbe2dd92eeaa3f453453a551d87ce0f02a8dc5e701863c22a8cc4271895545e3749515a6921ee2977ca2925dd544e19d80d2aa231ba414f87bea5df4bbc3ca84bcaa0705040a5950300ed543e1188cfaa5df4bbc27b950d897e1064039950b8c6a49f42f3550984aa2e8c5d38fc72061541e64a90faaa0b18b4a7c8634a5df44f43cf880b1ce9248e00a90f125de427c4488a172942248aa81d0a101215406a2c836ca9ff13dca4e54fd878252845dc528f864e4a3aa7dd3f9182553e60d29458a9ef2fcc5ad94f58be22f62a79c4271749140628086be897744f425d85510c5953c60ff8b8ea9df0c5443654ed802a0542a6cc39f06d1528e19b94d891931e143c884ba8c5f2324a51862ea9d70bd417782d4a947125424885c10f7e4b3c61483d30c6e06aca5154e987162e1aa73c2a10f7d53962f78b6c9d7f30046078ebf1829538e3c487950975538644094df867e0cf478454dd8e062202a1ccb91064e50e2a6dcb3b0bd1536619e8220a9831a644118582a93b1a5441752d3866e5272317c62f119228a451f870309ee1dd43c394c125a5535e96782a10f721efca6ac52710554b4e96985c30c464b3c84b87b7012a20aa969d2cf299e535429392d2a9ab4b3c2f494d3834e407aa68cc6b08061fd2a60c62f293f1a54a6048c98c5e527c38192cf1192007c57f8f3b03560062464c62f1192527c38192cf147e1dd43c394c1299f187c3db85811055533626f85e8a987095497748c9a93e1c0c31794c30c3e23243db54cb974631345c654c986ce0dbc19d80f09a93352400a4aff8b822bfaa63c38f189553164408e6906760242a61c62f0b76530457fc01d0a522bfaa60ca3f297f13dc41754bd8bf62d3aa5dc255174d52e65fb94b7a0d62f72a5ac5ed17e552ce32d8076a9631874340866d295652be19c833b1e1152b65cb8bdd04a62e02a55c17f03020db2a49c099292552a69ad93f488ab115422b86c6a94f07bc04954a591b6380295cc8e72571528e2c08018a9430f9c5be514d9d0235cc4428ba316ea4534602549f8c5e1544a4f81ab0c3e1a4ca408019097d527e2dd862f0aa23d6c2f1549ba59e1122a4bd35b06d14e9617e93a4a927026c2244aff95fe18daa1ac8ed1ff53a5618d945c95ff05d40d181508c5f50d438192cf15fe18bca4b9493035651f474a87750f0e12cc04a882b291a189ca4d4e95a92606ac57f94350e064b3ca3e94970c5e51e4a4685810032292474a9488a93b0ffc1b6549ba8fa3c22a4cc0191e11525e34a9492a92b507c607549395fe18bca48d223190a522e02080450bd150d657f862f083250d43d292d1291652344648581003212f45328095291e427c34085ef1bf1523e3c8877f105552363db87bd10f60f4c31a548b85fa30a404952d18c5a18cc43d92d0a9130054a3f4e958f0a3a5257fcaff0e064b3c3179489035651a62dd9468a9132bfc38192cf0c5e488ca4184f7290e265c02085e8932f170c4cb8014a90f068c04885c30c61520ea3c948309712bfe3178afea90b006400a8045203e33d2a29cbfd18263044a298c0495ff1064a1a948115fe51843168f3b0b023c3403a92ea95ff106457f80190c6a12fc43d948380ea4bcaa40c2fd1f624baaa3fc095149a17e43408df8a8fb00542bc87a58b861e92a3dcc1328d622129dec329277950f65d18c13287a2dd2a3cc545092212e2a3bcb9f0ff62e82a3ad27d0c6551ce5d28c1516ee02045c75471a6b60db2a37cba3171a0ca41de4ce799ce2a52a36c09b08814a269448b7aa8d70e2c5c854698d26006400a8f0881831e040605467802a0082a32cc19176d518e34c862d28c317042e18094a8bf17bc5cd4aff8032005457f84bea8bb23c4436545b82e649f2a2cc0c528594e6e2f380cb273536f66de89af10f1515e0658b3b285a04b2a2ac5c10b86024aa29c24f181551465ed944f8bde2fd2a26c5ef17ed512e280854b098151269b18bd2a88f01cc03a841aa81b13dc24784bc9bdf1e44436854b097518be317801f1bde503436f870b2882511400b814d035618cc29082a909721ee43ba87871055511619e82f928870a8c0f75441887a) (ReplayFast.packedGroup 6 0x1a2ac9d5b70d2a4b6633795950c520f6419f92d9149a0084525838b2b2551fe3858703192a16ec14291bf0c5e1d1cada959b0f0e51fcadbc33d05523ee40f7547f8d2a19bc998862907b20f6c19f82a7012251fc52453318f4a244c3db9331149a291c52587f92aa556d638185bb050a566c3c394792b1d56ce19f83c9149a292c7df95090f71563eac78634ab371c0c64a95a10b7646fc142862f0e8e140434a95950c52566c760c33d1d8156be0d480d2a94f1a6c19f814f006251f264ad5a10b760a148df862f093e3214316863126b2567c2a28527029a0a84ad78f5b2b66538ca5383d7067a4b645268093146600841c58c94a94f0a840a68c85193a0b3ca4e94a70dd2562264ad535192a3082ad9d5af237e0a142dd9359054218c40a6862d0a4e5684317849f0e8e1e6cad983d71b76528c42682d4ab67321464e83f7059e541c3748fa11ed2005aa83ca4d148e285c5198a152b5207fca8355af850a16ec9ac82a1190a18bcad783d7067a56c602280410bd556be14285bb193a3732ad6c31f10d956ae11d82feab533f1c44255a790362394a7755a58c5a18c42a2814700ed5686142862f1392435cad0833d0552005cad1c14d07bd568637085bb050a56748d08880ab3f16ec1429359080622caacdc66f2b36567619f8880ab3729345238021149628548d89552ab2746c4818558d8afa16043a2558b867a510e37294430482005aa78c29d03dd52c6a788b76a45b52c45eb51bf850a18bc8df8a292b1628fa8dfc2850c5e56343d28d83245a12f4a0691bf0f221dfc84b8cf4a37f0a14317958d0f4a564c84b91be99eb010467a9588ab270a14317958d26e555bea21823b1ced48b6142862f2b1a1e94381922d0f0a1dcc3c595472b2d48b638582850c5e56343d28d832b26422c3ba84b900e6152c916956f2b361dd4ace559b8e16422c47f87030d7e314c341959aa887510c00b559baa4e2c8aab7d56f0d0a3e6aac9c2850c5e5634ac987872b361e94aced09714ca29242f68a54ab370a14317958d2b261e943858787097201cc916854b00ea1c0ca028e352a4e203c6298b22a45b0cdc1fa8dbf245956664069404ab270a14381862f2b1a1e94ac99597a12e0254acac7b72a4e20aaac9c2850c5e562caa355918c66563e1e687beab171c2c19b84b707fe562aac6c3370a8a10641ff870b2b170f5c6b492d3054219a2ac4c093012a024473b5579849e2e72a86d28f2b0e56149454285850a550c25e877f0f22503451495792b1221eca865589883216ec7555587a51e2e946038c0d16ee2e3ca7982310ff630ec1c38e84ab0b094c5c58b8916c22d1c11887fb071a560e2138e85187556063fd872caaff137c2f34eabaa4e14047555475a8ea1792945d28b16f555f60ff90eeaaf730ac37b5579aa865034a4e5543850a1e2c3818a3f28f21c2c6b3807321ca3e1aa4fd49f17a952c6606864b17e1527eaa18c06a8e30db41b383a501e1439643f863512263c0a142d0e50e061c2c14294b1147e13dc3ba878f0f0e527ca38943d1816304c60287fb16ea2e8c32c8c6b001e10444828231084e0cbc61d947714ea533c74086a5070551c632c947128bf52b412a945ea8e3196432f8c6b0aa2003c20889050b7652bca388367073a03c406185e90d261a5c30f9527002952c614290e529621dd451f5577a95e2202ab7c9071f8152c614290e529621e1c51f5471a95e51c2a58d49f050a154487294b1147e30146098c0b0ff62e8c38587470f1e50f45db935b084e30ec53a914d070a55968f08366a963527c14290e5296228faa99c7f92a6552c6385874709ee1e3ca58882f0cde1a0412a94bb16c62e7c5d08b7b0ff6554e1ca9030a96316ec2a894b12851527ea4f8284aa9f550444e554d8676554aaa3d49d1f1a15fc26f5541a9422e4aa41c33b14994dce2dd9546850b55044e490e50eee1dc4aa68285115622ccab7870329062414a15840b081a103c231854525e6553c12a801b2aca03cc9b9943eaaeb2e4ca92c25316f9520e4e494790972520caa780730a96006ca925541a1ca553414288ab116655bc38195750f125502abac8ab116655bc38187a128f238d2ab7c4f7096e1e1c687945b120955b673e8c3aaad72e841298b8a8197032c0204d1f8b76347aab4cba51736192c5cb5565835206843194c538d0e314c3195561aa7e22eaa98c0152913522452455199092212c3624285a1ca0a143c3870328f2520c3db87bf101e55b49a44285a1ca1c0cab7828498a706643624285aa9a4394381954121ca1c0c2dd82850a03149c62942858c5e4394381954d2aca1e3c142956111fa12dc28085bb09ee1d1ca5f866f1102179c512810100820ce4a8b94bb287a3efca84c7f9206151de14d830f05a9370e1c795188a03026404b95311056370c23c819f1e810a162dd85010a4e0a12280d54d21ca12dc3a3878f0a0255a42dd95650e161c0ca5f866f2ad652ec12a94772a1155aeab5836706da0ecc07780eb00ee2c8c14d94a6aae74d24a534501aa9a23fc2805571a69207ba863d0c71769559687287032aca55be3ba89c928f2553cab6c5bb1225559e165841caacb553487287032aca5506a3c84b929061edc3df952700e6006caa0809910555596ab3954d21ca13dcab2945b8d02516aab5c339067653140498b22aacf105c87287031f0e))) (q (q (ReplayFast.packedGroup 6 0x86c2dd93592b8352cc7d255bf82fe034aadec7f9214156ee36d87870f1200d457585bb2b3e3154adcc4df0bc556de40891ceab6b4b3c7e554b38cae52caad7c019203e410aacfc527101e1eda8dfc433237d55ce49c898b06154a0e03a92829f4b31e47d25543980a2f645ba8bc9171a2d6c6a8c387064e08c46a85507921e01daa3fc2cf083d512e5238a33149a2854a07c38f281d4bf62dd8637029e0a7414c804509ae0a127adc2cf07b51c0e36e86df008118761cf8ade850b170400c814d0c6d00d601a8f5b0e060a14247865f0b821874248863724fa007497e4703806a3d6c63585512a8600d47ad8c6b0c5e1c0c3ba959e9eb7187401a855128fe3d6ca838285003a1704248863702ea512aa83d47f006a1544ab9547f8c5e1dd4381861d006a1544a3c84b9003a1704247863702ea541ca25d27d25fb347c0a8462f8c5e00d42a88f5b293a18bc20c80350aa212fc2e0861d289618dc32f801d1e1a4bf40a880992b2a18bc20c80350aa212fca258c6b1e1a3154162947ea5fb18bc20c80350aa2512c97e8c6aa89718bc01a85511eb6527401a85510c5e12fc2e0861d24e2196c20c8637003a512c78695af02a202640cc86c71c6a5652ad7c0350aa218bcab9c4bf0b821874938865b00ee550e20c92fd9e1a539a7f5c19b262118be3179543091e124430e92fd0c5e550c00e80352ae6197c24885c10c3a18dc0a880990e06565401a95730c5e550c3858c6b1fd6315416288acab57109c5dd43b180ae0ec2ab9c62f2a86123c248861d25fa18bcaa184910b82187431b801d006a05d40a880990e06565431795430922170430e8637003a00d40ba815103321544336870b1fd630a442586c6a9ff2f442c78bbc8c5f18bca7f87030c3a00d42a894790972170431b81752a0d18be30e80350aa218bcab98077028e06041ec887f067a0cfcad0c6370a523c22ab9d5730e0600d431795a1096601a2ad0c7032b3f51e4a73558f8d7a11e2ab9c0350aa21e1ca3c861d0972170431b81750e06541ea7380769e2308c45b44c95a5a60cdc1618c9480d3539c15086250a4e3c448b5806907b5540674885e2a9c71dcc3bf84c0a08b41145e854dda67e0f6a6fec8ed1bf9529e23c888708e5528e17b82f30e89523e5e285f317a9187630e8495006a187ca939442a8ff38d44564f11867a0a741ef461d806a18bc142861d1e2251fc19f8f08a8ff1874a6e8a28a8871a4c34b8018a6631a0c3438018a38b0f5c1758474a37f0c5423c43cb8796528c16a513d97862f4c2fa8b549e374714a804035806a125424884ba9bdf2e040ff8b68992b0ffc1eb4c798bde17cc5e048c98c963a92280c38f16c912f62b9858110d912ee2e089130a02549c00c43cd862256aa01ac0350b760a1431784bb097a3214316863126b2567c64e814d079a0b3c46488d30f5e2202464c5451192149c1428c790dd2510cab94c798a8a2324293809318f21ee43818f1a897b12ec2dd82850c5e3c4425e8405080601dc2a287a51e1112f625e84bb0d2a18bc1428f110b7632546f787a52b1e3c6e37095889bdf325431782851e2200d42dd857913fa44f43bf80691101325631782851e2200d42dd87030ee614040348dcc897b00d43c28791097912ee2dd82850c5e3eac45984bb190a56c263cc82b291e1dcc89e44bb8d2a12ec31782851f5600d42dd8c79192a1e9431a95890dc233d678d87be992b18a489e83d90efe0cfcac44c79897618bc1428fab006a16ec38187731d5618a41ec89bf867e468225dc62f050a3eac01a8c79006a1e141428791227a1e9450b8793142a1de4519849f237e291c0ff90fb144625fc50c8cff012a024c2dd84bb0cde244c3a38a4b11761fe45918231070e23dc12c83011bdd00d6ad085bb050a46fc317849f0e8e3254a3f8f11006a1e6427b89bf19ea27f43d286351226293452380931466008404a83cd071630843de8a511056361c46288ab2a6933d6ac7854526763c441e494a719e926fead0947f006a1e6427b862f050a325478889bf13fa22cc3d28cf4937f5684a3f80350f3213dc3178285192a3c442dd8501137e1e94aca87b7118a22d467a49bfab4251fc01a879909ee18bc1428c951e2218a445983d9067e33d201ac62f050a3254788866f0b7646fc3a38035137e538c2a287a50c6a293452383cd07161ef43fc880d2062292a4dfc0350c5e0a1464a8f1128fe16ec8df8747137d3c4684b86291d8126fe1f089bf13fa1e945268a47142a285c0ff919e93fb21f43148f10937f1064ac74035a8fe325433795a10b760a148df862f093e1d1c7d5933129c61e5403980750a5a15142a587a5122622cc5268a47012628cc5248a5d142e02541c586cd110a294452b8a4f1b0e34d46468cff188e1bdc3e8950710fa0f5c3d880350d2a292a01ac3270d9a27f44df80351e26261c85c893914be38e418e8fe3286e2952a83d599280a4e8c3fc88ba9f570cf47d553318b760a14317933110fa0f640a78f08a6635684a3f8c950b760a148df862f0e8e127c998880d294e541cacdc8e511994cc633784192661564e0e191d4a8ff3254ad085bb237e0a1431787470e061c2c280947f0f12564cac785450d2a0f26ac786291d821404337806907be0a84153807702fa0f24ad7947c879329345238a330042292c1c587fb206101a619f83c90126) (ReplayFast.packedGroup 6 0x293c6468cff188e335412990d11875335656c8b15173e2d8c3fd8d53046239c485c88bb0da61cb42b48cd48153362c69a92330152330a91bd2232b9618e4a03507d95de42b43a39237251e1b6caea8427149e33fc45e90d120fa294469a8d7307ce48cc3e18efca46f42b494790ad172e42b45cf8aef17421fec3a38b7b071622145278cff188e42e45d28e7114ae3b745288d3520622c5456c8607246e1f0c9159229141548de5778747071622145288d8b0f421b6c856947d25b248dc38b81f1041a09fc1a98e79142603545a481010251575644295d19e8a17cc7be4f4587162dfa577d0ad28fa1d1c3c487870db61f5c5778ba716f22f347a2871703e2086c10992f30a4214a403b936b1496170c0a280ed01a603dc6098c09065e08c41c78101015e01245af4f45982a2e9c3c487d70db651f45c8832907ce1c5c6098b7917220e543a381f11e8945369fd8b5e95df1f5c36d87870f1242b4a3e874715de1c5c0f8821b04264bcc290852900ee45345ba8bc9174629342e1833b028a03b406980f7180a0cbc118810116b601241c680aea29b51f457787d70db61c5c10d90ad04261e1c3c48747229a2da42f98b66a29b0e3c979852100ee14a40f895d1084e4532ae9c1450c6145362dd92f30a4201dc294914d14ea22f445f87f90cde1ee4aa895c10c6157465ca8b9f16c6284ca4485c3067605140768231110a034c52b8d4f020209740248b4895df42b43eb87890e8e2bbc6088b8d17460ca41f386db084e574477e506582d64192ae8cb75070e453277ec9ad14ea0eec45e82911df92bbe85687d70f1251f43a38aeeab9b0f9c19483baaaab2d142fb8b68991717fc5a3452f845e14ba577d43b149e33fc5778c8b173d2bbe36d8aef1875322e9478fbf287629446c59555149e311c52b8c8d0db62b6458a8b6316f608c4625837f085a322c577c7f915dd322e818872922921cb485186d3121a02cc6458352aaa719a43185489871e2d8aa3ec7070c5d503e1f38e28a15b01a438487e1230e42b40a3833707fe52ac1ee87ad2aa542b60349187028e056c3f187e1281e1f0c3a390ad0f1e51f455c8afd167230146058c1318222dd43fd8bb7291218e4a5988991d4a2fcc53486791dba44c4853547d828e1f0c3a3943b149e33fca3e94892b9a2eeaa44d33f2aa61eb429494dd07ba189c210833d289551f631c94b32876294469a889928a142b60a387c30e8e51f46028c0b182630445e487fb215a2edc99f95cf2aa61eb429394dd237610ccae150ad8c7252cc44c8bf314d2163c856547d828e1d1ca3e933f2b82573caa987ad0a4e14a4a6e83dd0c4e46ec219833d2911573e9ac863310fe1eb41ee547d8f863064a3e95cf27f25722ae7c7c3183251f44428a4f19fe5736aa1866f2b9316ec9ac55538b7618d2aa1d0c7117551f631c94b3177622145288d351132301c5e58c0d17ea1feca3e54d187ee0b1c1eb547d8b1e4552a07c7d700d1437e21f843d002a437a912d47d1909437e210843d087e2cac84f90f1281e2242861c69925692bee1ec86211575148e1e885230c6d0ec640c886c80d300d41d886db0e2e0f2457d8e5b25b201a46358e1b080a01dc29087a52b2d01a636d82cf29ae01a470d4e5b8db61e24424924c95f753444554627867e48921e4cd83043631aa1d8c0350e8e0ec436d90c31cb6189c96c8a4b067e170c0a790df15f6565429083c9259e06ac9d152d98b82572a72dce5b15f6565429086290a52293419f925b07930f241ff83d8a4b74b3c0d595c2a1871b6c19e90970552572429085270f72084403b882b028e4b3c7604e5b9cb617042e18a4c9cb7572c86f8a4c8c4f550c36d83b10e8e396c57d95950c3e14a41e492cf03562caca3e801700421fecaa9878f29110f2657d95950a5218a4313861f0a423b041e492d89cb7396c36d83b1218617042e195970a4e18acae6948aa1870ec43a386db006a572c86f90c329160834a1d4e5b8db60ec401a8a4f19fe430c72d85c10b86565c293862b24b657361548ec10f724b3c415525b8b82170cacb862b10fe07c43a38a47146600843fd88bd0842496c1ec4e5b806a0ec48618a4f19fe1b6cae590df2b2e396c2908527055208443dc935900ee20ac96791caa1bf0cfc0a79531190a18dca6b92cf0a42149c03b90df0029396e01a95cb012a024cacb8a33004220ac29087fb0f7222f41508acb08424d6403b94b304fa06040bd8e5b14bd572e294849d0f6e15fcaca55c9a12e0aa40f785270f720bec41555c79bb622f2ae2c4cd093956fe318862d028e147403b55bba33e291aa98c14f190a45ac1ec8637296606042a3866ca87352cc3614aeb8d7e11a436043b1806a1e241d895430db6567cadb93a3029a2bac760953095d71084a1c43b18db656dcacf83b115d61a5cae155318e2e3d6e5658f5b04392bae1d886db0f0e1e2401a874715d61c5c10986970db656dcacf80192a6156ce1ce93e895d71b6cadb959f15d619bc62a87b90f7e1fe43149553035646ec76095b307bd554e3378017002a2244aa98a1487631e1c3c480350e8e56ec1d89543866e16ec6e650df834e56fa1d8c6db2b3e56dcae18717029a1b6c0f88acb18aa1efcae28521043a01dc19e8ec121be500c21a819d0762550aae2c2cf04220f7419f8a4cab87005484f55bb8db61e1c01a95bb0e2e)) (q (ReplayFast.packedGroup 6 0x1a43cf822b16d253945b4866f0b4e3a4c2fb8b4527f61402749c5a70d462c34366866f0e8e181c4428a51149e361c67f862f2aa62d94af787f906173a4c45e422b8e8e48dc9b5872300d21e7c1c7882d28a257f45288d8715921d1c52b8c8d045e1b34af58d4f09c208ac5e886770cf224e4493898b061617f40268f1104bd08ae3a38a57191a08bc36695eb149e311c67f86070bde3a4c6b5822a95a71b9c56955fd964217bc59455fb89f620ba9b5c74726d648daafbc5a711f657bc9fd86c7101e20440de8a42a6d701a43cf87230cde295c6a795f726d508be1178807243557e62a086f6abe317dc5ae536b8e8e57c49b555f78b4e57d41cc8b1927f62c22afac0a501421d1caf9c23104bd57c65278cff0e8e295c64689870d46181c7498d6b071e1d1c3668a57191a57ac5278c470c0e08aaaf7c5a711f657bc487c7dd121d57be03b81c3287157b61508076aaa71f6c29086570aad4dae5278cff14ae32344c385a70d461b3433786072aa64dac1cc8bab27f62d3aaa9cb210d9a295c64695eb1172554a7d3cd351b0e1f3c7d39326abd700f401d872a95671b345288d8726ea2b246778a57191a34d40ff923b0df6317471c8931094a2744005905515662442af4c5f71695579e2fb8b469d271b345278cff14ae32344c388b9032e486c393803b1d251c8e034879f17f21c8c5b755e198d64d62abac65911de373a391c747246e293c67f8bd30e8e295c5278c8d188e55d4ae08e6b0c0e1c8caf095e69cd7201c73555e18ada5782391c875032e065445e87230705579e3518af1165a282aabacbd32b8219bc2d3957507322ec49fd8b54aaeb181c3a38b2d15e21a8caba936aabcb14842ab536b8cde4daaaf1c5f716a955d652b8c8d2ae948ee1f7923aabc315a487e55db832e282aae0c5ef17d956ee35f87dd296555d645c81970e521c9c1178e92aaa7065c3938e938ad2282a317c747093e3a4c31753e38586445a9b5ca4f188e295c64682310e563f3c1c0422b84624daa005c00b04561324395537589561f3c37b536b87020654aec5237871e2212856c5690912132283ec8fb038a4f8a72dc16f038d389e47d85a70d02243c700d4b30d7d28c64028a309897133402249ffa76637245a7442580ea4dd2054c8fb2b821b0c35f81c30b4a01da034c425015251f44ff8e0111e61b6c3ef80690e2e14cca5d8217041a31ac9798521285527fe2128bba8a67389c83e4425815251f421285330db61f7c96c871713fe312c1068217149a4bcc63585c30a42386c455942b00ee24140b98d4698972e8c5db83e5215a09524ffd47d01521f7c36d871703e2109496c85330e8e312c10c820d042e4bcc63585211c3622aca1589050a4201dc0b983e118d627fcadd4c4ba8fa02a43ef86db0e2e10942998c4b1cb642b6205907d843631ac70d4e5b87ca517a625c7df189655d4713c2cf0fbe1b6c10991830a424bca701c21b18d622ca625c8b30fea19644824aef98762e82299c0a90fbe01a2212c0a928fa1fa403484250db61c5c10d821318d64bcc70d852123051096054947d0fd21b6c38b8e5b11561fd41678c6a815314cc60a90ad174e51f43a38bbb084a1b6c054821907361c5c70187e1230e21fc9b594a90a5205fca8240a998262e44a35947b01522942212d0ad0a662e9c197874715de304c60a8c0f18122c145608b4116f20e3c4428c4b14a210942118d3522b2389c3fe893923fe2f7477ec6530ca238e2713cc0904620e3c5d3832f0e8e22145278c4706fe295c6468e2699ab18dc0ba91868a6733546028aef18161fec8568ba318222ce455c947d0e8e109c61d8a7514e629dc73d8d3513563b7479c8efd049a1e3c5e4907d04321b6c38b87c3230e3ac441b815b0b160c048ac889b1f022edc1f0899107364fd41848e0301de0b5c19c80550a6541f65d18c1118162ce455c8b8d2996456436d9233284e57342a087c302c60a443dc87bf1f02149c4c4882b05ae0a4a77eccd5180a2bbc60587fb0e8e42b45d18c3b14ea39ec7408b7504624a94713c72d01ee130c2dd85e69c07086436d8e030e2d335683e90ad15de51f43a3955309c21e3c66a8e27110a3e4caed8a731a6a51f43a38885070a1b6c1c7850116ee2da42f785bb16da1a0491b94af1dfa577e38487e1240d3bf636d87171dfa086c109852725e5576e3a38885187654fc45c832f071e576c3fd8b70abbb03bc1b74efd8b761b6c96c87172b2a52bc10d852127d1389e5278cff1c4e301c8298c0c9c4f293c67f8e272a7e15b445c87f9149e311c67f8a51135634d419791131dfa1f0c8c3889902b6576c3fd880316e22f541c78651217240daaedcb73298e300a77ec32f149e311c52889ab1ae61b6c96c87170f721edc77e821b04260a446cc852107c20f0ca2a809300ee04bc19d80ed01a60da407b83852049389e7138a4e99ab2e7c5d08b6329121fec6a9888510ea295c5278c8d19fe311c66a55d98bde282aaa9d07d215a2bbca3e87470f42501caa995d7979617cc5ed55538432423436d8717230e1f843e195d7110a57041c283911c0621fcaa98a731a6a226c1f0836f01de4ecc5a755d78fc21f0c5288a4f1a6a33fc44c86392aa621fc701839b218e30eaaa9cc3b2a7e431c33795532951501e5ca85f3172d41f68568aef0e8e41f4270878f2ad64a3c7df943b14ae) (q (ReplayFast.packedGroup 6 0x321452f86e904120cf485081ef0ff24b461138c1919f521061508c550c7221022c9d33f0b2609aa420d5d71756164c1f0889d0f77299c6b995d48b270b5431382090be62922115c0350506062c1ff80770456070c6e242838b4a554a115c22b04f20a0c905418b87fa0c640c543bf8cde002c3ca884911f60efca599223190a4d6443d87b90552297a1dfc2a10f721ef443d8e910f7508ae19b960307fe062c03b94b3028e488c1ee82a905ea521c223418b8542085416a400b80161f64115818b17463044034800b1082216442a87c316ea2ff46028b3915721e7c270882d0e8e1f7423787db02b60efc5db951f17e60954a1c81af17b21b34914864b25a22b245308a6b18ba33fc50889e30d6236e42c9551f976e52ccac954399746102423e8479070a1084a8f8ee8877f056c5ba866f174630443668b3915fa2ae4270874717b250e45f986770cf24b4456485bb20160efaa1cc66f2bde2eda0c5c22b0016215441687dd08de01a43cf8c0517fa2dd4608956d02b61f0c3668b3915fa2ae4270874717b250e45f992290c964b445648a6714c229ac62e8e7b19fe28444f1822f1b72062aa1cc681287155b60ad87c30d9a2ce457e8ab90e8e19bc5ec943917e619dc33c922925a22b245338c5d1cf608bc6175439828e52cca1c81792b9d002e0058d852bed53be6c593b98baa0d4a713ce93149a1b9c9dc400b8456002c03480350f3e57dc7138255174653bcab685bb14fe293492dc5bb029e0cfca988d4b07be3e8634b82a700293a4e374833d1f41062e617859303161ac2713c0690f3e08acafb88fb0b4e1a04713925b1d2557de1158bb6aadb425c7d58521267d427e19f95309d272044ae181bd0d8d002e1158c1100d22ff460286cd16ea1e7c3a38bd9176e3a4cab68ba3213e1b34270800b100a36e4775ceeb14e9002e5f98ac90d9a4b4459c8ab91dd229d45398d3522ba019471c89d51cf62bf455c800b20aa0cbc4a4509f845630140348bfd16ea30445ec879f0d9a2edc7498bf3159255b45d1874725a22ce457e8ab909c219bc33b86790b76109c1df80730a4218dc7a5d27d0bc90efe36683bf100e3d2c11743bf985e24f44e983be95932b243e8909e877f260c62e815b22ba0fac3368a6714c218c473d89a9025e002c14983beaadb0cdc1fa94ef2c0630f41eb85212bee053415386e72b3e0062a77d4ef0a4e203c84b948d0f7a4a0c99a8d4aa9df10cc21a95c2a4b7203c2ce84d10b053a4e2d38e9311f62e8c92d86870d06570c40894eea4b7169c39187472bde1fe4ab68e6e9d27169c39183ff2c063a4c34386832b86496c15386e90dce189c52655f7a12e053c52652d18f9e4dd484fcc2b24513a4e1ff9603066e3a4c642922325a2293429386e9055256dc1ee814d213d3a4ea5982a118aa189c1ee8a4d0c4a425a53fc6e70a52571252ec5fd161108ae034879f04562f5452e85a30e463a4a52ecbd517663a4c52e8bd4845729fc11550f1802a43c2afac55d0e4d53963ec85210b4619742ab544f84aa2e6aa18c5210b46155aa05d60126aa502a3d9d183116508ae11580690f3e1ecc5e995c116de1d1ca188a4f246d50c65d888fb0b4e1c8c67f96068f6701a43cf87b316d253945b485a70e462d9452ec5f70d0257da3d9d5f52bfa57d411580690f3e29745ed8bab071e1ecaa02cdb9201622fa3d9cbd115422b943668747110a40c45288a4f0ff220146c38d351f4e33fc3178ac9117e1084a188b97289e01cc03a87db0a42168ca028557212e21f4373863914ca22740a787b2a89f2b945508bd1206220144428a511a6a3e9c6c38ac9149e33fc45f9431172e1084aff8b811fc610bc5185431a2ba402a52ec38f14b92ace4f0859294bb57d4366822b00d21e7c3a38885206229443fc88051b0e18bcb048a5d156601cc03a852d0fb614842d194050aae21f431c8621289e293c67f88bf08421b3452b8c8d2bd629446c38cef1a6a2b2444e85ef07c20f645cd83eb20152ace5278cff117e10845288d8709c21d1cb0586930d2e499c5598b8f2862340c99f82a70f8636ea559c4212bfe53ca52ec74700d21e7c270822b2bea22145278cff117e10843668a511b0e18bc81887f92c1a01cc03a87db0a42168ca02855710f621f437486e70c7218dc10f8ab314ba54c4a794ab38d9a22145288a57191a57ac81888051a6a2acc44e85ef07c22e1452a960f818a0db2b06c74700d21e7c270822b2bea58244429031100a513cb05ca4f19fe22fc21086cd14ae3234af58a511b0e33bc69a8fa715922acc2f78b852bfe2e6c805915b8ca6456ab04c5ef175d57d61c795f4ac0f22ec3fc95070cb6564aafac6812be9541e2379506abff4d6c19b95ff18795816408831508664a6c23c55f580d21d1c4428a571a9e1e7c2d38723045657d4b028bab2a1257bab02c747110a169c39190310ff257bc5dc8a4f19fe22fc2108db90e8e1b3452b8c8d2bd6169c39184e115663bfc5be960387fe0cdcb00c3d92bff0f5c0a395eca6d73154532422b94fe08aa848ce9317a929fe53f8d85175529feaba85ef1b0a2eba115c0690f3e1d1c1158b7117aa301c91b8a7f1d2717bc5f742dba12222f416d82e504b129fe3378bb3149e33fc5288d350b4e1c8c47d95ef0ff221344078811117a2cac21081bd08f229fc36247238fb600d4aa9422b8e46) (ReplayFast.packedGroup 6 0x52cc18e865b08de0a7c0a887bb01522bfcb068042933307fc1ca834f1332264c64092bf128d31e600c8df88e4711bc4088fb08b2b4cfc2198478836f361c6c5906113ed02a61cd8215050d002e0058795036e02a45ec8bc90bda55d45f9440798d6187c31084068a2f4cec45a440788060a84a73887d07b906de054800b0f2a06da141cb9b06522e120dbd5751f4904c699f9600815304c4034800b0f2a1d1c30380a915722bf459c8c0517fa2f246088bd90d9a3c4c0db8b8d050629cc45d88bf0ff2101c7748ba2880f2f645e494b517b22f2421085f516b6496c3408bb71c4e215c9fd428389521b346c38d3519724dd4497923b03f238e44988e2d20aa145c4fb832d1222131424641b798221b345ec81b717461e545e485f50bda2d6c5f98ee9065e29cc4fb8d350b8a398c5db81c50f7506de3ca8bc903160a0c53988bf0842580c3ed81b68507062c3a3879517921b342548d870dee1f0c0dbc5ed17e61a0414140a9826201a400587950e8e02a4a4781b72b26523caeb86cd080e3c4c2f98ae516422a845cb8b810b2a3df4442459586520f9c5288a4f1a6a362c4d58fa719fe313470088bf2222402c4c1816b02c60d540fc90f6880f2a745708b1d172a2ef45bf84071e8a2212203ca51149e34d47d38cff1c0248eca0241b78f2a564c3ca95d70f2a1d1caea8a5114ae293c6468cff130e36e445f81b70be608ae1358baa836f2ef45bf8b1d15c22a7469a8fa7125e48ec71c842f127102a6034800b0f2a5724054948e82a31c8c51940a980161e547d2822b026201a400587950e8e1c8c26080a90d9a01c43ee8319042a06dc53a8e7b13fe17cc2dd868102a2573c14f8407175506de45f8421222a0c640db422b8d9a04c4034800b0f2a1d1c2ca822b01531a040544a33863a0e6c47d935b08e91c8e2d287228b2b31e45de422b80ea130418c87dd00e208ac53a8e7b13fe16ec0a886810b760854ae7829f080e2ea2115c319117e2ea421081b78736101c47d8474829719343e788988263052c608806917fa3014366800b0f2a2f24126882d0e8e2f642549519036e2e34098892f0fa255ea098cab915fa2ce42f68ba306520f9c25486cd0c0e08ac5338a611dc6275c4a48cff1352391465c85b50b6607e44868915122224a44f18a05131224c42ca90f7026217d433f804b098e13ca115cba306520f9c25486cd113a18e4328822b0df6286451189471a2a17341aa422b967248ec55c8e3913020ca41f386cd15fa19bc0fc9055129226b486090f6836f052c5ec800b0f2a2f2433785ed17e656ec0a5800b0f2a2f245ec95190bda2fcc337822b108200d4a5981b68457052ca8c8c110cde002c3ca807104564a0c2dd8a3284e73a442f4422b806a002c3ca806917fa2f6460286cd0cde1d1c1158a6714c239ec67f821500e22e8c5e48c050bea16ec5ad81512b9e56f461d422b842a0c64038822b04e62edaa8cc14b17b2002c3ca8bc90cde17b45f995192b77215442b95baaa33576c141d439006a0a0ca59807726b232140a3887b149a3b041548e59033a54643dc55dba872002c18c933307ee2eda0c5c7dd03154cce1508627053e29320dbc28300ee06dc9998a4c845718e4731822b176d38063e883e9113502a67d280a922d10b9617285692bb5052e0a587dd10ae215400587950cde38047d2560f913248ccab455d38f2a3e9272cc6e92b3e396400b53918bda2e6a420c01f0dce4e420a5c00b0f2a052c7d280350cde0a0ca59807710824cce2e195d2908319bca599223006a0a0c03b8795108206de99986e92b3e545c0db9342abff12a45d54e599022545a3ddc8fb1b89052e034800b02965722115c39b11f63714b05836f2c1a03c20a8c6e70a52127472c8f488297002c3ca8fa50f7608ac00587950e8e052caea814b00e219bc3ca8a4f02a2170c519c6310c5a49f474885ea82a319bc911831900e257fc47d81510dd24284acf884b10221b140de801682a3291c0488a1314660ca40a886cd128e16bc31855ff882e0a7c52f53d596fe17cc5c0429f84120a7c16a414b8cde488c139814b14be4284999c84910961afa139c215063201c403a839b11f64d6caff960b28ee0dbc4cb80f08297085418c85c30c625574062814b002a4ccc14d87b927b609cc22182fe8f7708ac00587950e8e18e49ea95d70f7618e418c87952a9e227447d83e12c1627fab06c1bd0d7a4ccca1b560b874e071423e53d5845619bc0058795042a4f545308cff280e27fc2dd8c3b0ff24284ae796078dce14a456755cfa91652bc0759238a7ab002c3ca95d7042a0c64038866f1cc64f5416a85c10dce14a414d959f1c6a18dc7a480191096066436353d5842a0c643378e6305aa0a7c14d95cf0b8657bc31b85271d224f5400a55ff91f606f46e255f78be62ea2af7c33b2c1d573e0488095007e010c143839b164508ae337800b0f2a08ac42a88570fba11bc7d281472966573c0bc86c4845701a4115800b2b931e54ac9cbc30be62f4aab6c521212d554e0bf80768457002c3ca822b1f4954c6532864b14a94aa619f953125520052a8fc3bf0a421efaa1cc6e70a52567cadb8284a59301dc1ff817f06dd164e0a38636877f0cdc96480768457002c3ca948f006a19bc00587950e8e0efc115859329665722420caab1491164e141866f05420c6462a85931082))))) (q (q (q (ReplayFast.packedGroup 6 0x108418592ef07361a042dd83f5229a35a484f93df06dd0c2e45e819708420e6c5788b2d0d46181c0e2805102564bbc0818e7107ea35a45058e0d0ab2407a0cac151001601a4a2987990f360c2c6018c070f8a06543a386810a722e249b08c0714a2293c69a8cff113248cc45d88bf0c722e7c3fc92230842390229cc681180e300c3a3839b17aa17dc5ab81c50a723a9445d92498c7229dc3608edd0b0a20d20cacc0718061f143a38195110a0e14924838b171149263378c0718061d1c5ea85f716ae0714028812b020614e49248a7314ee34d476e8899106a18e4a2cc5850d81492657a8b310d46181c73888bd187610840cb8b9f14160fd42ac8c3d1c1a2caa29cc051038a04ac08187f90b7643040e28051025a04ac07580ef2a6616ecaa2820b0dd255bc93e8d4b0c622caca9e94b2832b301c60187c515622bd459886a30e8e181c5288a57149e34d476e8cff188e226444d922b0a72200c45c9459141606545c4453982da20dc41a88bd056e45dc29c9248a8b30e6c6038c030f8a294469a889b07c2226431c874714ae3b7491585bb0cde2bd459886a30c0e200caae8a0b0c6206145958bd51c1a50b62fb8b569c1b0c440e28051025a11cc219945886170544005806928a61e643cd8747061650b44428e0d22a345445ae4e0d8d020e1460687fb0d9a1d1c706542d981a295c6468a7d0986557a706c1c500a204b409580c302060e2c5c7942d14ea29dc7718e7b1dba18bc53e8da50986089c706542d8b7630ec4178ba509a21334022914d203e4eee11d93ba9c1b0e6c0e28051025a142407785850b4220f403b8301015129c653882868617093c3668151001601a4a2987990f361d1c4cc830b2af622142fb83850b761a045ac81c500a204b409580f7020604041c58b8b21823834aba88bb143229d431795349c1b16ec34090c10202040c07b87f91c1a54ccaa2942d04163a04ab78a752a7d55ee3668a51149e361c67f862f117622fc21087f90b7629fca9f8e419d26496cac4430b8016266412786cd02a201a4a2987990f361d1c337830b110a17dc1c285bb16b207140288a89025a03dc081810107162e2c8608e412aea2864317957b14ea54d67408e7b24361c9c1b884c31c1a29fc4a485092a8a50b42e3859b04163da4a9a557b8cde2be459a86a30c0e22f45778421032e10b41fa847314160c5c1888559296656fc73b557599fe32f445e83732435390612789990e8e17dc5ac8885070a01440e2812d07162e2c2dd866f21822a24080810301ee2be455a8b350d9a181c3fc8805100e3834aec81912a665514a1681cd04162684ab78d3513563e9c5d08e011e9e0cbc1f58e4113ed54ce2dd942914fd0c2e0058999049e2be459a86cd0d46054403494530f321e6c3a3860714a2295c5278d87191a33fc623862f130e0c2c40288b92a662e2c5058195832a38f61c58e3c8617293c67f830aaa67093c3fc8805117219bc57c8b350d46181c2dd90c114fe282c0c281952a6650b41c88b58a85b0e6c0e28051151204b408095451c1a082cab78ba1285a4a946a582272ae155be65685272add54ce0ca95330bee2d62a99c39b038a0144544812d0202551481283811c1a082c5d08227267105460a894bf801601a4a299091297e53ee5f685ef17a552fe4cc9451049e0b962f78bf082a31a045d9815100d22ec43a380690016514c1728e6398322212172c6cd0d46181c52b8a4f191a33fcaf59523181a2cf43fd8a7d1b4a22f417288ba82a32ecc0348bb1001626640a888ff00d2514c3cc94d5297e17dc73154d58b761afc27d85e2a1833e44a574e63a96601a4005879911fe430436694530f361d1c7318885070a2d2c10a85bb14fe52bcae7920700361ba4a8890a12a7a5352731d4b30c7201a4005879911fe43043cd8a51149e361c69a8cff0c5e2d2c1d082150b7629fca5795cf06ce481c73195332141054600588ff00d2514c3cc879b02a22f4c2dd914d2182482c1d095e282a301a400594530f361e6447f8150a7bf051c07841518e8e054444285bb070a4304905914d842a082ca5995bf190a5622860c6570b421afa4cccbd7049e2f6a0a8c6cd14a2361c31785bb14fe054464286c30c624d64aae958903320ff410a8e770dd251147d54151866e196c32b94b307fe085415086272821002e00594fb02a2361486041518016304c5ee944d02a2002c5ee90c100d2304caba8998a22b2f74525c5f716bd266647d91ef0f3d05460058bdd14962e9c60a8069180230243668c130e8e05445c883e706522664abd415180162f74609815128993ec682a93df1215054652590c111f6195ca59935b06363ec43ca960b00aa05427d8d0c100162f740348c130f3e169c8a64a4b801643047d88c85222a488c99f8a4b0fb655b27d8c00b17ba002c8608c131f620fdca59944caaf72de4abac79525353ec60058c131f625132a8cc21f03ca0784a8f514d8bee4532a78c4a50b9627dc19a83331215501614e820f26b94e8e19e94f0a53717cc5e65115990a488c52582a9067a3eac1ee81a3028e11bc72c50c180162eea84ccbcd0be62f72830c2a70c4d3ec632d94b308de3ec41509439101e204431393a314960534805c33d07b93ec615094392142189c5254e5783564262713c2f507b137e618a8811253532063168e570c652bfe14c83d682a3) (ReplayFast.packedGroup 6 0xcdc00594ab2b3221ec37486e70ab93fbe46393350c6d364e34a88a5a91604042f2455d866e3c24075814f2785054600580f591c6203434288ca80d3323476e87ff24360b6441b400b801644ec0058c1302a201a48b7911480d32eec005c06900161e6c3cc815101ea2ff4a7d8bf917f61fec3a3855d170e22945aa8397110a293c67f8bb111e6364c24092ee9b2723cc32c803522524e9a452d16f1761157645291390a7114de7f784c88903310432f836598d222ba07ac36501ea2d6c24094f517e512060a880f507ca2eda07ac0f506ca0c2a07ac36501ea24121a2c48113aa132207ac00b00d21e640a8834506ca03d43e18c4102b6364c27087470d46396c29b8885072e2d2c3408ca68a6f1fec5288a571b0e3b746468cef196e4c9c8bd883514fa080429b855c9cb7458c5ac4d93a5822d1a2aec55d22d924164828b4f0bde2d4a482c5fd0bee2f4207ac36501ea0c2e5ab85f717a903d607a803506ca0544034800b0f3216ec185942b0a42579431a84fb1676179a185c06900161e640a880f506ca0c2c48288aa861700d42dd8a7f22521a04ab186311cb657ec36040f582a219748a68d0f00d2002c3cd8c6b062e0a7c3cc80350b7629fc1a283650cbe03d432c830b0d26188430f86970b5a565443e8f0901a600542f0947704fe1422185c1510cba01a400587990b7619641b283450e8e0c2c9b18d9309fe178a9b1c8850716443e8878b84a6c30a84313514d8e8e002c1a281510cb239043fd914d0cde3064818514d801601a43cc914d09fe20ba8a6c06900161e6c3cc83650e8e054432c89051c821fec9b0914d18d619749b182cb050e0e146c98884a6c3089c9a88cfaa667197499d88aca02731ac451831708e939f617981e70495398e7fe901286cb01a4005879b0f320544731916f074e01442dd836500d2002c3cc85bb26c230143cd81511cc645bc1d38051068a00d49f485bb14fe302c3fd83a700a219746358d0f062e0a7c9998a4d17460404094896b1a9616b428484c3187639f453e536182a2398c9b0944886cb1f94620865f037e04b409581711a960d92a24d16f21214fa645983fb1a1e103c29086352a0a49f4094536180d2002c3cc81511cc64d841fd8d0f081e019c32e8521006a155c27d85972b2a21eca85536180d2002c3cd879902a2398c8b783a700a24d849f487e5188206fc096812b02e2352c2dd83658b5a18d4318841906c94fa69b088b302a14d860a8865d26c201a4005879b0f320544731916f00a20d143a38d93110a3df42f7838b1709364e2dd8a5114ae361c6468a7d1b26130c2d685730bc54f7e0a78094a6c3002c0a88e631c8245be47981c522dd398e7318bb6a5a319744554e63a7d24d840058e63120a4b4445581509cc74fa49b0806900161e649f493df25a20d140a88747006a44a499d8bb31cc6295c6468a7d0986516a9f4c00b17694f7e968815100162ed445993618f862ecc034800b0f321e6c02883450e8e398c3fd874714a2295c6c38edd191a20d42c28d938e8e1b343fd862f1b254b461a2815100d2002c3cc879b0e8e31ac32c914d27be100c16592d1070a22145278cff218e4d82968c051050e431c9688bb2a7bf002c0a88659120a4d8e32f893aa6c330ec8dccb9b0bde2e5a8a6c00b02a219644828c6b0cbe0b3c49d434582a20d14034800b0f361e648a69361073616ec8dc840b06ce0dbc19c9362a37316ec9b0839b04164d8c4be94af2182133434b91b8a6c7102c45987e518821f9c7b380ed2a0a14a48d74f67828e3d9c1df53618736102c635865f042a53228a6c39b081601448a688b318824b9e07781bf0259453675f840b18d6228c10a8317015251dc14f824a914b19646208035114a22ca89cc3a101de070451548a58cb24b948c188a522531684af2434582a201a400587990f360d144828ebfa5ce4b921a2c65926e610642dd868121821964318937314fe14848c187b30fce3104334814506da082ca45415182a20d145fb8069001644e4a29434582a21d1c1a2947b001601a4a298151222a002c034879928a605441a28747177622143cd8bdd27f216ec9b090c1144e0e146078c01182a1f1460486cd160a2b042708747229a299c7718ebf1ac6171c252894903a60dc419887291b4e2434894514d838a22648a68639042a1b042d093e8868b01a40a88c0118121b345288d87182a002c6078d630e8e3afc35187c515822d043039361172208041a251c78bee2f721a2cd35113622641f783450a7a471c500536180d2002c0a88c15180230246078d871ac61b343a38ebf0f8a2c145608b4106862f749ba8d351136226415d8653151e53c471c514d9c7e226a0a8c151297d39065f88e0d8bde2f5a185cbf10bfa2d620cac24f17e105460a8800b00d2514c3cc879b032a2fe45fd87fb0e8e0c2c45d903114ea3a046b994e90e8e512429cd5e317a50c2e5ff8bf917f61fec5788b2d155a1a8c12687470c0e0c2c5c3853916aa0e5c4428a5114ae293c69a8d8b1dba323467f8fd7064e38c45e987fb117a065c1cb83271e7239c473c8a0b040a48ac4b887cb1f0114e65c38af1165a1a8c30383a7038a0144096812b29d203540818327110a1f4c52783e119fe311c45e8e712172108450584730ab20c4480f430b8e8e2f4c1858a751d0235cc9b195e286172fe45fd87fb117a)) (q (ReplayFast.packedGroup 6 0x4b6c911863310fe170c3d6941b01213c6e005858309f61b6c07a94050f424674a3e87471196234c4739129284a2c6c3e187090cb6488ca43948d10fe170c78d86330f5a07bc52f548da446220431880cf1cd2297aa43d5a914a234d42ae8b92a33b208c293942b2966467296dd4b325b618b2a02c00b0b0613eca3e94050f1e52cc911948709be5272a43c5bb2ab94bfe2bf92fea8f71b4c257458389f63e942c1800b28b720944119431a8fa50c2a25d22325063352a18c6db0b7629fc2f28881203e068408280410c6e078c3d387168a2f145cad7928326d5145e00585bb2b5e145caa38cd58a52488c66a88408e0b21f438283668b0703d47d285bb2862134493a8582a1bf1b6c86f5449aa2e555c0495431801616ec4659205120d0aae36d809b0a4e50ac3e082ab03d63e1a902cf8d240a1792a15c527159d50968c39128a80b085c8464f4b9e96233a964c727098652724fec52715e513ee27d89fd00153d2e17e85bb0a2e179450d92ff203d13ee00592c911ce2ee400592c911ce2ecc00592c911ce3d2c3a384fb104a50142dd85e5203e040ca1954058ff2295c6468747293a130c6d48bb0a7d33194162841a89f7002c96488e71e9613ec4694d93833a069c09544fb81ea1e643cd800b0e8e16eca148a7f0a2e1794a4e8b1b203e13fc27d82ef278618e49f4888528660e1460c8d9304160a1a9f4ca511a6a4e9e9d38bb0a78718c4360927d03822cea9d3c8990f8a2ed2964cf4b00164b244129362a6d718c40d085e4a6c724142dd935da79217928ccc015002e466450b52ed8736082c1b752c981ea3d2c9644c7d8a4231f2964c9070016234c21c843b203e321a960c4390876499a910c31708e5481621c8517203d46762cd8099284a32048cdc16f0d813d2e04c80f50016208c2938f4b22da2bcc3fb887b187e466c4739282a337002c07a8799120e166c26894c0a2db01cc2aa8c809e97149c005882301361edc3de887b0dd20aac31b80711e952aee40d843911a103d6005869501ea2aec0058787101a1f5c902916322d945be21f8091213f170c84f516d8b763224ad751638db6567a55dc00b0d2a2aea8a6c19902de53b255dc00b157603d4a3e800b101a1f5c894c6db259e437e3dc8d990e2d374e6e98a66a1430ff4a0240f5801603d44728afa9fdf0cbc1f392209e3b11bcacf40f581ea2eda726c39515c538d600b8019142d2bee34a85bb031617948618abb1036534a4fed49d0b761a5490a85e48a2f1a5428b499783861b12491c3a708f5218621e8e9301251576a50889a81eb002c406855d01e9145e0d385e489771b9c29484ba8537330c5be40f581ea1e54005880d0316238c7d2415190f6053c78e862681eb002c07a88e5101a062a07ac151001603d414d8c6b1c990a6e00581510f3e0a6c28b80f5006a50c403b8841101a21848b78a5e90c3170c0a2914c8a2f1d1c0a8829b0c7256a45288d352a9e2ee214dc15101ea1e7c01a800b0536235ca728c6b0a2d0a6e0a880f50016248c430814700160a6c72c843f1d810a6e00586950535248e005880d2966268c49190c321be2332491c00b101a248c03985212ada56643de887b10fa3fbc57d4923801601dc0a3892315760a6c21f8e589247231c30f960110fa38d214dc00b1576437c29394610c6d03d6005880d13fa03d446b90c31196233434d829b0c3e393214dd481164503d600589fd101a4284110841701ea430c46588cd0d3653ac00c801514bd03d600580f5250627f420b880d214208849ae829b132e1a6434d92670032248a4cbd2231576297ca43899693fb002c40690a1054231543dc87bd0a4e27f4210843d087e0054a2549fd93fa2aea0a8c00b101a05442aec85503171a54465415182a2574c0058151031600d42ae879f28624d6c894890500e20e7407781bf258144a60c580350aba1e7ca18800b11ca2034a8384fb29392b4e2e08ad2831744a4038800b101a458c3dc818b108201cc2ae916d22df396434d95031e8145b603882ab2aa251548a65163831644a4038884102a221ec37489051b26002a894c151225224128a6c6950c6144a60a895d30016203401a855d0f3e50c403b90a12252567c3dc87b72a560b14161852914be170caf780150d3618c2894c00b10f61b9c6c9418b8aba0544005880d066e062c0398071028e580c1df8031087e523415492250a52466a0c5c55d001621840c5912890c300d440680770a425794a468861119944a62ae8035001620343cf943100ee0ffc85082a126c24dac0058151101a428415083fd26c231548ce455d82a2002c894880d0aba4a0c472916d22c606040bd8dc5229a1ee43db861f11a245bc97452c191ca37141b78477043e45be21d8e58a2c74a0c8b1866ca2db10dc4688621187944a646b8ebe8abb05442ae8fa49e8f0404020455d82a24a0c005880d0f2a15747a3912902fe06048a687b9222e0ecc1b75129a506002c336912922c714849764f478f2a4a0c00595191e8e44a403983b3259144a6941800b101a5664336887b0dd214843de8fef1f1915763ca8151001615749418841101a44a40bf81811c2e45343dc91172a9a0db28a6c87d0dd2087ca555129a506210440695990cda106c43e86e90a42087c3de836d055603ac0494f47866e52ac941880d0cda168c7a395ac8abb1e540a892832a32) (q (ReplayFast.packedGroup 6 0x1c44a3c821b04264bca858c0eb06d1406e1098caea03351e47f7d52728512a4e5498a549c6707c48624dd58dba1c3a2e7c3ad18cd00be0e5802f0b9e34cc5dc45cf805e072c69985cf17612cce2dd8b078bca178c46f92148b9f2ecc01785cf2162237ca438bb4960723e480c499991be22222e7c02f11ea42c214dc389169500be14d802f25820a6c01788e1119e10846ea8b0f070a0e7c1d483ab25160a0c2e7922d293e504c32587c5170a3fbc5b645cfa5164a3c4cc8b0714ce3f54740901b1f7a08c45b08b4507ce38ca141cbd317022f5c5818b68805f2ee45d98bb1175e1b346ea802f161e2eac8fe81cb0b7649c493a8511176a2ccc5d4402f9baa2c3c5d585cf005e2d542f88bec805f49e45d58385005e2e6c5f88283170a2d4c3e2927e8b9f37545879279075a54f2017c38516fa192c978928f0d9a5284626899914ce1f143a48949005e173c74b5279870a2e7c6018bf9171249e458183ad16e137566ea829b85362c3c88b8bb3222e2ee488b8195260e54341d68bb51762093ca5b5307874a42fc5d5419597ea2fb45f7819517ed445e1cf83a9285d26669478b8b16b254b41f3838901c244d23d7c99917a50a6e3d78bb3175e1ebc5dc8b0f0f5e445c9838bab0c960a6a983c5bb074a18c47a5cb3b0bc92c3e0e5888e8f5f1ebc983838507520eac7a58bf517da2e6c5fb8b8516da4c4c5718427161d4c1e47b81cb11251ebe47b87aea30b03140b880f0a22f42c447b8bb3175e072c44790b111ee18e414d81cb111e16ec2f19283216223dc98383a323fa4b2486084cd1452461442d884f0a9a19b40bf94ab2356445c0f287b8a85336643df429b8c0e2e4c5d5838517621b3414d8bba998f2ea42fa8b4a85372ee4213928f2a9e52845338a611faa252467f89a90b6a0f5445e83bb077a2df414d880721d6426c663519d8aaa153443850b1839622227a5cf4b04aa4bc27a5c255172d1ebe0e58d2e86471d6c5b741cb83960c8c3d788d51e963c9a6ffc2d111593206475865921611ebe0e594290f5d314e3ef8ed88f5f072c191919d0f5e23ac32c8e5111560b4c629841502f21b0a629ce510cb237fc6878c9f0a9e314c64047af83961ebc0e5919d06464b8ca9fc255172552fe12a8b9ea95f2e1c1298c00a8372f345ee8e3717ed187616893050c3a0d9a460c23111814676a5f94ae8647072ca14919d0646301c5cf941b1806072c3d7901b97f22e245b8838716050c8e0e594290645187606380f0864718748ce83231712406c8ce8c09233a2e7ca0d81cb2a8e094a8d9c0dd2365406e8ce8b9f06462f540e58bef2a7e0952191c323233a406c0e555478f2e4b4280dd1a517650c8e8ce8bd503962fbc19185ed20350c8e8ce8bef28362f540e583232a7f1e5ca64c5ed178946760e59429233a506c0e594c90b764b243cb85e50bc648544708bb92a7b2ec45be928b176a1f142ae8a671dc6340c5b25535888254ce0ce9310a99352fca64552f8d9a093c5ee8bcd16662fdaa6ac5ed17e15326a6494d4aa0316eca80862ca9ab4674a0d81cb0f3a5434a1788f929a95436a8c947328b654345dd5519aad6303aa86c24f2a17094c5c354c9a97e5322a83c2f90495540e60687fb182953d65fd87fb180153b604c952ea9cb15543fb54c9a33a506c0e594c9070a53941d594eca9e31f147f754eda836467431c950d1722543460a8ba7180255f45bc54c9a8364674a1794c929cb2eecab59587049e2ec2a64c1cb11f22232a60c21b2119397e36f8e5ea97f1ebc0e552efa5de3002a57d41b0645519e00b9466a94b150c2d5519d83964674a14c78b2591497619c925ca1bf0e9407781c127f93b6636d871725b2086c10992f30a4e437ca2a8ed90125437e41590dea33b072c3d7941b064618760e5861d0f5f1e5c964461d8b76072ca0d879d0bca178c86084cd242a220444386e92a8a2b7a221c4a917990c8e3ce85bb0396178c26684d121821794a148e6911020aac8ce82472a8a1ebc3da861d08860bfc191948d85920b2c1b65487849e2eea980d3011131516ea2d8ba6a583238446788cb10464b0271ac0151c6951b60ad8076a8b755e45d054318bda2fd2a12c1df0085506e0e58791259316ec96485e4a80b2e6c9b5c5ed17294bee00e8106a5b7109c5cb52d18b7635d4964c5e31d220aaa902c7f325a1455e1c38b8c8f3335d4155c62d25f618da0e5c7990396002c15594a5176d0aae2dd82aa8a2f39ec39642ab8f3203d400582ab0a2e516c3d04517a2ae002c0e582ab10462094ae1843b0f32002c3c790bb0a2d0aae3cc915700160aac9024799a2ae002c7ff85bb0016072c3cc8823104a570c9b581cb17fa30443cc87f90c7203d460587c5113230145338e7b0d9a002c3a392c88c4731ac31187e72a21455e0e58bb68f3316ec3cc498f887210ecae14799839603d43cc800b131e48145db514d97562df473c8b4a8c670264a3644fb82e601da0e5c4fb00164b6c46c86590d86072c4118825229a18cc3d39156a5b713ec00591e99ffe3c6a8cec5e5233a041480f4cc7998e04ea8ceca7f2b613ffe46d8ffe8a7b14f4afc5129970e1b345c44f1bac122eaa2c1c8e723d113ee0058f1b104a160c27d86db01ea50143d0919d28613c6e005858309f650148948f1b1196239c5dc51298db651f404b90df0e12461c3f1865b0282) (ReplayFast.packedGroup 6 0x488c3378a5f20d5107e169841eac130a9c96786272c030b4c6504fa1880e225448191b694bf48a45308cff2a851e962a984c0880f2ee420384810b7621f452f814f0f4a352c1ee8fa102a1297e37486e71e11101e24085bb1102101c19f833d14bd535e24085bb29ae21f437386e91e12053c3d2862702a20f641538697088d1e96453933b0a421e92a6bc5bb110245d62dd833d067e3c24203c529080e31044519174880f12ec2038ec29ef3535c4818f79002216ec6e6833f067a1b6c85e805711123c24a3e8529093a4b64755918702f6051c0bf86370bc204927bcd4d712063de40084eab8db63aacb008634a9af55b436d87df2676535c45955d7abae539a0e4c47d086a0722742ce85117944d689a889cac074d9c454555d91ee5572acbc52728c218d2ab6d56d2b2d58060a39186ab2f1b6c3f085212b2e5184aca55fb8756319aab6c7e12ad9572e1fc9186ab3f053c43d81512b9618da912c14f088e005491283d923f2567aadfd5bb002e5104adf4f67866e10047b3936126aa024c04884469ecf31ac6c187e51ecd55eeabd8bd4ab9714841ff4ca18fee539465054cf8b8214a475595cb2a4e533c93855f98b4621c2af7c7eb1ebd579636d833704264ce2af1c071043632c2acbc6db0fc21484a9395951d56533c28c8637029e565aaedc78d07464c62905c33707fe482c1b4821b01de01da1dfc7e1077d0f2636d87df0792576638b80350e21535e63582a129ce535caebc62507b527163a989c4abab249c71c804d03f60982ae9c78512c5481619389488feb23543fa92052675573e46a848189024cce99988aaab9310fcadf55bbab760cfc0a78030ab7f0534760916f812e1a6c142916eab7b1e5c68d42858a520a12addc825054e218437385290f811a6634c8ac30a4e208c656946128c618dc94194e507a61ef2ad6d28329c956a62618506a4db0cfc4ca916b24da034aaccc8bf117610843fc8e929cff1b9c73f45938a4e164c78e5587812e053431886370a8e268c33683dd02fe4aa429482a9012155f623e82ef08ed55ee3d78bdcaa471e348975483aa462ec27fac32f1fe9430e10c878f0e2a482498c84b329053cce472957b21863ccc4c7953caaf7239446790c3131d55e610c92092ae555d66358630aae70a3c14582ed0495258e36d8962aadf0d9c10d95b2aac70e7c447555d8f0a224aaabc3a318c13dd61d18f74aaa323ec18a87d7102221a293cc79324f1462e21c918aaa9b0eac17155479b1e3ba2a98c015003254c2a9ec81b1199292600a8019002e29227bcc3ad1ef154c600b8a64aa5b007400f8340aa3b153c2d6550d8aea232aa7ec317042e3cf2a5bc1bb0d85528625b8076a90f20fc38e883a8abf15b42af883a933b169c4ce4db38b4636caa3ac7c9040232da518c74f146147fe8ac91fea8d31a5ca3454578d4602ea454c8a918494b863c392e0a6071024981535f8b624d7a0c5c81d03161b847e08da111961a7ca2b4fa391de4fac79f8fa2a8af2c6c3a28b1f05ea1f04967854925b93d568e98f54a14f45ec8534f679ece01da954c14f2551512e44a94fca85316eca3a40698e9201a2809d1f92025508e0529572a38b10cc8e253fd8342515a73bc0191ced4e060bf93809397319c9fe48a99152272a98bc231262d4c0e0389302930f1d2c4c3408186860202119c6d50465466600c91989bf31aec6fc422f8e9e08ba64ac07519294f4600f93d0a5ef007c97b52ad91f64ab2923c329248d430643f90c08e4701c43914861904a21822c1c6910b0502a618b80a894ff170453f4e958fe23a529f7c3292a394f0e19c9422a68f239c9a352cb8db24b2a6d1c8e71b453d4e3748f5296671a045994abb91ca2aea9bcc68b27dd483619c93789c7723cc71d51f7833247da8e4c491239147e616991f8a2c70ca4325919318993cf61d3920c84671ffc1198728948f1ff461742818fae458a08ec0b521ed00be0e5802f148e4b4408e8b0b259216ec2f2888f055647f493984190a2104760e5802f148e4b242dd92d125c617942f1888f11120aac26692730a424f0c20c8511023a0ebc59d82811e7a18c463588a711460a7c16a948b0f6a03347c353c38db61f7c6b38f87019a078c1a052d191d6222278cc6db0fbe1c3c587d0190e212c2e36d87df0a661c42523c02f0396284e4748dcf0cb235e432e865f18d636bc45682cb019f21c450e85a8805f00bc2dd80cf14261b6c96890c11101284e2dd80cf0bca00bc0e585e30db64b4444080cd0682078c38a871109ea1f8ca5993c2819f16ec0e58b0f070a033c1cf83a9142652fc44485e50bc623dc07b84c3253e5464a5d82550ff62d8c11887551615284e0e588e11111033e2dd802f019e4b248608dcc819f2ee401781cb1e322c3c1c285bb0db6512c4408caf019e07c40f18a13148e54c48774f19961e0e142dd802f039622242f285e301ee1334a14890305561b6c4408325019a522c0f187110f861e9c469842117722e4c78c855ca85316ec2f184cd005e072c2dd85e50db61f5c4408711019a078ca455413a8261d6c3a98b72a8272f1c3aa8b66a087482410c828f05160c4412540cf8b76033c0668d4b20854bc647c8892a413084c90452c18be22e6a189c21907464824147828b0626092a945c6db0fae49fe387871128f243a293cc3ad1125431636d87d70e1e)))) (q (q (ReplayFast.packedGroup 6 0xdbc0bf95050a52024ca4c4a9382a207246fe9563142752b412a936b289d232629494cf2b5a4394454c07300e21fda310caad15e22cb462f41c982a21884047815111520724310862f15261a5c33783b50b763afc7848c63288639fc373852914fe57ec1539527066e1f0424f957b032a1f0c3fc942111925252317c5bb0bc6179426884cd1d7e16eca45954524b610cc9544621915205442dd862111ee18bcae98a931d7e3fec5094a938d2e1a4c92d84330029284e5498a648c5f16ec5098ebf0c5d284e2dd90c48c5f284c3ed882f28720112310c8a90c4205442dd957b0c5e19bc34986971d7e38da317c621115216ec75f90128c4322a40a885bb1b9a33d4317956d067e284c34986970c4210cca4c4621915216ec67a862f2ada373419f8a130d2e1a4c0a8933f29320a9c04983db0a5218847554a138b76284ca8048a9a5c605420e4c1510752072445483f514a64f0c7b98271244a404a454c8a9244b054413886970d2619bc1d48f73039209ac2dd8ebf1bfa38de0ca8e7708660a9c92d95890dce14a462a87c10f861fe471b8c09180e527c7524e379c6e192c7528c0f18021b34a0d4e3797fe30345e586cd1c6d37f60a88dd987523182454c15103920ea47b99501250616ec75f88a91bfa015480987931bb1404e2dd927102a25404ad690132b12431692d814f086a10cc6a595aea02752f496c4dfd8b763afc0a881c9075235046e68c6711ee0cfca80956d142719b40a395a0915316ec75f815103920ea48fe8c610bca55cc938810100825404a5e95ad25b107261d488ed1bfa0fec3988ffb18d6404c18b81c8880f23b4454873082a3101c5098150994308c45b24a1394261e4486e4a13911e4c1c5d743598b761e1436d87d7218a2204388835918cd05460a8802f0cde101c5098ca12a7e47f63c98d1a994352e45dc8baf1dfe29cc69a8ca12a9d284e0a8802f0d2e1a4c20388e91426373c3c98c6b0c3e1c8ca614151880e43743c885bb111e054419b91fd11021b6c7bc84d1099a16ec19b88811d7e01140a7959f0d2e178400a80d306c23302713c4b3205d33d636f92569983389c1ee47038bca178c08084cd0e06495c7844151a1ba101c3c8888f02a20ebc68485bb19ea3afcab9866f0d261a5cae98f09067e053c08088810bce034c36584c301aa48946048b79172233046005225977248945d755d38dce14a4a21881100dd55ce2dd92710bca29fc7a354df90e2219c178831ea97b126441752f9a5f2314c2fa8b52a5f3314c5e0511d975642fc5d750cb9e12418608085e69a1323a4240415182a22fdc5ee84070f2644720a8c4070f26418468485bb1a363afc6bc88e9175e432c0a8866f0d261a5c6319225a4b60cfc0a7801508420bd41ee88bf07c229cc69a889d1943192c5d54c639e12041c63141519942522c64289a302a1432e8658bda82a316ec2f28ca12916041492d833f02a2489417a8626a23b346c8355061880e1e4c68d8ef398a62eba75fc33d22393766111957299eb574c6e684b329bd314e6298bbd0be22d32629c5ed2979297e2dd85e30bca3a4452f462f8b761b6cae987d728f256dc67a86370c6a510c51f4407977637646298baf0c5e014c203802f0d2e1a4c33785bb2a7e2ed45d980ab1726109c5d8824f1de62ee426185ed1752179cb0a810725f2289400d8adf110e3afa629cbbb1bb2101ca9f8bb520c21e2c62956158a1e14342a585aca0c3101c017866f1dfe37645d48fa114ee3b74a9f8bb30ff6314ca3e90610f863b62830c8350b1e2eba629c8891616240a317cbbb1bb2101c017866f18a654fc1d2888f176a3bfc53a8e7b1dc62ecc2dd8e690c5d02ae96d8bd31e2202aa317c5bb176229f4366862e98a7101c0178c531bb21e2c92f90bd12061a4c36d87df210a3e1caca81e3043a187c8304c539bb2101c629879d248654fa629c4072c2a377c1d28903111e51f46295615880e37645d4944f0bda2eaa6ecc407005e19bc2dd90dd0f2e2ed45dd8eff14ea3a0473d961517623764b0c5615880e43746b795bd17761e5c017866f18ce00441c29615120558665d98a7d0986179c07b902517255856b0a8efeac2f17241a85615a10a07c49478a751faa4532b06c78d074655e2b04d4c917a9535e2f68bc68c5f130c2f38101008218bc56954698bda2f0a86ed0dd175d504e2f68b7e9d77095475d5061859e386a7d0d41318062dc43b68bc49ef3143424a92649ecf1a4c34b801728d132862dd85e30bca125c52fcb3b0c6d101e2dd8407066e39a46e688811cfe3d9cac4925b029e567c6a58697002a00cc153862707fe0ff42908ca10f79101e7bc840729ae55ea203cf79076a101c44a81950c963e8452f86e70dd25624a4a906102a2268c6425061829e352c33786972c1a00541f0906094bf3de420388952c12297cac485bb24ad584e1678224ac130cfcb04561185a2089252fcfa11ef2101c44a8195076a533c3e195ad244652543378a5e9f43101c44a890318e63e82b04c5bb24b6053c6a596110d2e582400a5611829e352c2dd85e5190a561c4d195ad2b6a407a7d0c407112a240c7bc81951f421b9c3749589029e352c913814f1a96192c2dd91b70bc6179c3378697203e0a9c31383e120d6583675395429f43101c7bc88950b763e84b0692570b765674ac4560d912a0654a6787c32b5a) (ReplayFast.packedGroup 6 0xbcc17b873e878f072492d81c906b215f42c0873d013603021acc1c90dc207241e3835924b6149c40f942b28c252cc3164359878e072454283588c470a843ee87b887972084aa443598b760d6419e941d03910d662dd81c90fea1dfc3b983c706b20f2c57d8edb00e2188c64280f3133e2bdc41093971d564392642cc8526c200548fc90d695ef267c4108b22933f2bdc2948af28feb0f1c1ac81c91d860f2c57d87f51346427c999941b0fc614a400c882115e51fd60e48ec30c470a14ace8090878f072437083c68b271cec435452380e6267a1e3c523078e34240e487790fea202c154925b0e7e1ee44d1823d0fae10d497e4523878e1fd468481c90ef2148ca3085928a4707244d184350c450f1e0e486e1078e0724291925b8a4e207c65645238fea0f1ca30925b1102148c04a43c783921b843fa92a9078e10d42198016878f0724a1787730f024aa41e392fd8b760cf40e48edb25fa005cac5961121ad50be3fa83c70392268c21a93599206222297ecedb2b0d4aa63fa81c925fa10d495489a2a5fb4bf4954c5bb03921dcc1e387f52552053c1e995b1244656b462a52a983921dcc1e387f50c6e18c42a385292b5a19b4967817f255256c297ec3c70fea072431189a29d8717042e1941a8c47053414280910b86188a4d1d2911636286c39f462383923b6c31886371346151c294866d283605fc19f83d199824aa21e3c1c90dc21fd40e483d1067a507419e83c70c460aa445983dd028e31021e8d25b07a21704a2a809125c6111a1e8d25b11020f44318865f079e4b8c76190b7012200ca92dc5c32b391fd692d8d09213e07243bc86e10fea205439e84d926b11fd60e487790fea0cf440592fc8feb34240e487790fe9506e02180450e851fd684f87f52666202c2378b1f15ee051ca2a8d16986b136461a540b91da350a398c8ed0e61496e0e4925b2816506cad689c90392506c92d940b2b5a427c2dd87f521ae508600c80172b61506e0e4940b0dc24b62a05c5bb190a502c37186e52b61502e440833d276e178a9e1c327170d4ec65ee8bcd26db17d45af53599d260252999d09f0fea435c00c8017008a4ec4aa45307899e4bda97ec73f0482079cad19328a5b3197499d8c6b0cbe310415095d6993b327443f940b0fca1484ac888b2993b2204af08c9d0fce22ca761cc411d854a463a191c10e79496e0e486d90b7633d4440833f276e20ba48fc81f123d495e26784b315a5489e2bd85770e79297e39f857f0e85230625b933a839300bc59981c88c5f15c4363449991ea49e21e5c0750cae4d62017c1c90d0200bc1ac83cb11f23fec3178a5e87970724340802f0b76178c1ac83cb11820cdc44084991b9a0cdc4408e692b3e56221e5c6810b7617942f188f52612222444695011d221e143c994b30c6e4bf452f811b0d8e167c42b8865244e0f2c44048c183921a0401783590b7617942f188c12af638dc92b84d1099a03dc2dd8ebf2b12551492d833f029e0404954829b064e1084660837d07c226846c58e77253a2eea92bc1c90d0200bc2dd85e31d2218dc0a7950129664bf41ac88c12af6130c75f9589297a31543e087c30ff2495c48d8c09179a4a4460052579796301c9488bfe918316ec34085e319ea495c26688c10089495e2dd86810bc654047489256a53b39445ae528b84623a12313ccc10c4e0cf40494d6d867e35b292bc65b1dda52ca6fbc2310ff63a12191cdf706462f0a922cd650fd90c8e1918bf8a44b0f848b7c8bf1b1e226a88bcbdb179644162fa8b5ca1cb290c52485f52a6143165ce8b9f174e2e841278ba4a02705dc23e4eed8db60a848c387be9db346dc75dc79d11113aae1d5936c9cff01d42a48c709cef0c9c9224e5196ae2d641278b5495f752cc9ac491ba9062eca464c71505a21c3a460c33f1b991fd6142814d213e3b040484285812e0264142435991d6196472893332676153c35f41c98b76054434a802f039252742f284d1242a23541ac95bb203d07260a881c911ba2bec44443cd886e233a0e4c1510d2a00bc0e495cf0d32054434a802f2b9e0d642dd95bb2b5d0d6604c95c88393054434a802f0b761fd467a95bb039245bcad741c98b76373456183d11a9505460e4802f0d2619bc0a885bb25c60d6404783cd2af6065488b8f73111e1d1ca1788c11cd2192c4648e7f11022b7cac486cb2a3603ac261891b2ac229d42f88e7b16ae3bb45ac491b981e300448d8e42879b319cafd878b073e0ea4a8c94bf2976095402987fb2ac22d8cb0a8a7504621d54261851686b305440e4835911ee09c47fd8f1f1d750d660a892e306b206541e68c529527303c3e28c009183301c60a8b7717fe540ca7988c0919321f419d88c92b110f361e6835902a24b8c0e4802f0d262a4c43e88c923c10f361ac815125c606541e68c529c6f2e245c88b8f253a2e1a1e6c151039200bc34b869325c60d6473b942f0622445c0ca957b0cde16ec7fd8a9310fa37f41a0801f03d607a40f184df050e179c08c91050c960f3423992cf0f8622645308cff2ac23024607952f18010f361f08451079a1fe444e8a6119fe55849778c092a5e303a6fec01d019a55fa549c5bb1cfe220426f86e921950d660e48151152609c41ac878525152a4e2dd86db110205440e4802f0d2e1a4c6fe8a13073e39a419d8a9328fa3b648c387090812)) (q (ReplayFast.packedGroup 6 0x404105803e820b16ec140868502060684082943326a218c4ad88a510c7234d46268c2d16fa397c5d84c879aea0a0263ec28111ce1a142dd8c3922d130fe2f98bca95871ddc8974a4dab7656fcae4948492472d2473b8b7a87332d941cc8b4a90831f2c83b46999fd20bf446546958db24f721e9c1b912450a0614086950392207446588e11f360f1c4209287190d0a0e1418b96850b52aca3842818b761a5414282810d320f4c2f146998b76026456188230a4e352c61f9285028a4a0c336916d25d50f4e4208c7d2b8629341e98f33176d0f4e1e984c318fa2fcc5ec82851822192c34a94830ff21a62526cc7d05022e8c19788412b860f4c5f98bd9050a304432585bb0d2a4b6436d8b5b259213349ee8b8d07ce0e2407091348d33302c6028bfd182e374a1e9cc7d17e635245ec428598fa3ffc5db428198fa210434a828507a60a04a4c43d3850a31f442094991046149c6a58ac30d3232b40a3814f07a65084526428598fa210434a828498fb1a5497e8f2b25fe47a42dd93631a9630fc36d9285028a31f29b1c69525fa3cac97f88cb26c623947c691e90b76149c61f928329ca4baa795d1e925fa1a54a31828190460a047955463a3d24bf441185271a962b0c34c8cad028e053c1e98095284311bc62a5363a5fe18cc7c652fd8d2a21049b152d98b7649ba96bc01528413bf609d81d107813af68ac8efd23fd35b64698ebd119d32763ff92d68f63079c1214285993a570c142843f0f624bf263ecc7d0cd93276411946311951ec60a68ec1193a02443d88d6c993b4b6464e54638a4e32b4a3094632bc2228c15087bcaa5f3cf40ef824aaa5704ec1e055178dca2b7aa2ac21907420d9a97ec43f11a54b5e11b921aa59b1da43b58b669c3b0754605952f17f5075670e81d516e94aa692d8c0b17f61d8c5e3525ba5fa4aa45e44ca3979212a45fe4c3797a230dc5f648418d2a21040e483c725ae20a417a8ca31e4e16ec3709559259e1f043b995ad0a921fdc2f2863100e249f2420c69510823bd621c9202908321045db4d4989aa17b45e4484190821a5455d8f1a90831a54412884124b5325e36c92cc90831a54add8c971ffe51540e58841182e2eac2dd8ef51a9217dc2f785e502022d4a77ac695104a3e3421085bb1ffe1ba44408e69183222145278c47064a3bd26a4c0971a92024aa2ac695104a4b5c37082f90e8a13547d252fd8eba4bf2a24cbef0ea22fc264bc81b192d210604b809b104a1b6c3ef8d5d2a2e54ac420944928aa55d2abfc6e10f023b0a01ac7df210a00d438b557388ea11ec99f935b05a605e420e556d8c96553aa15d42b178a1d8c5fc51758f0645d2a7fd4ff17ad50e6a1c8bc50ed2300aab3c1a711a5556604b809b1f361b844d1553fa422221207ac77b01e954c65888f57161954be3b28b72aa432ddc3e28b72aa372ffc87d8b76a63747e498d4dd38f8a1b346e98898aa0b2ffc6d48c069d6b3ad46d352858132149c942525ba4b6234aa71c38b07222d1a7dac3a71f6947ee10991faa99f10f457f49ed93da2212a61c2c108e552f66068b8b07ce2e82a4fc7b323064c6aa4ec439104a2342a4cd5c92b85520e7c688cb0876241a53dcd351b1629eaa3ed559078150e63a88757178d50be4b68c2e94f7157453d8cc284231b7c1088710a8571d2c3ab8bc2a6531d44994541d9a8a01dc45982cf0e214d861d09318a66711dcab3847aa6531da45e252fd8ed22f0a954c75f17f949b6606875d17fd499e18b847304ca0b5201ac7070069496e4658439120d489ea908b9aa3430cf48d04f0f83723c3a8f5c7630eca2d9a8ccc23f278d45d611f8740a1cb3b8c6b1509f8ec23a5a761c82123d53aae657902f043a01d425c4ea7a44e125c9484c858392321401a4e5d9cba2b7a6a4c5c10a524a1261ac8210f811a6e7de8ba0878f07241ac83c70d3610fc7cd4b1f91c210dc7e043c786b21a541e34ad3874a2b6a1e3c35903923a9c6a48ad321ca07243b986e1078e35240e483591d4e30d440e8b1e986b0d640e4882728c2025461a8f2724e135260e483591d4e170c0a78d489d4f10f496b4ad395a6005c92d81c895a70d640e486e128362b4c4d192d700312b4e41384d90e790f1e599835983921b841ac869703920d641e38779090232ac2dd8ad2995732ac00b4ad383920f1c3bc835909024a4426d89a31d563b0c78443c786b21a5c1e346299d4e22ea1e3c5bb078e4b8c1ac81c915a61dcc314909f21cb496c00b509f83920d641e392e30d022b4c3b986290efe1d1c84f8c79163e54c49338019002a29243fc864b233200842c79300a13f4b8c3b986290f023426121958c95a7120494884db29c10f1e1ac81c9078e1de42408d0919562b4c00b4d0983920d641e387790902202c4e38697134634249944ec38fea35b2240c57d0b021cf21e3c5bb078e22048ba8480990b154ca71451d8a3a18d21e3c5bb03920f1c19e941c95a705340d58ec0878f072476d83c706b232143b9909f0c522c8c0a68ec3012214a448995ad0f6e00d439a8ad2a13f07246428773078e0d6484f8629a1ae208415387c10c5214a4b008626a13f1a1c5914c85990a4d62761c1a9035649b2755d38f252132160e483c706b21a1c94889a3190a342641082a70f8235b42948044990b1a1c998801528352bde17882ed0e7d267e35b88888feb) (q (ReplayFast.packedGroup 6 0x3dae60a867317d139767b58c1495bf2b7c0618e5cab1329d4740902499bb33743bc92430ef2271c26a8c5299bb1de466e8a85175d561e97c8bd0aaeb202c434555987ba0f5c0d18032aa5f10841eb9499ab562e4aa42c6452b8d520e5dc94678c8a2eaaa31d5ab1f79382e57b8e0aa843026c18f5411a52e29d474092a51725503660a95031175131e11884c70ffa1cb29f6d24717254f7e44c889d0a6a058499653cb8352178a9ddc20d21094bfe5d08b9d14fa2e7a94bcc3b17254a165f1867317dd499e47488889ea31f1c7a8504191d641028d7c8af23431f9c79f516598121d541188387064e2d0458288992602299c740916522db30241188b369f2f0cfc8d04c8f898a131c618410b864e28645118c4712fe345459b825d02160d4a625c87f0b7a50941b34a899f2e2fa45fa863b17b5295645688ab08063cfa2c9c7811115142ea7e94a087a701dc6a28f5e844701441d392ff063a4fb479e808d0372088c16882c3059e364c933422380a202a418e83a727da3cf411e8593037201dc1118a55284a133c259850b15120f4c23e81a702fa048a544c85b20ed29561d380e922d9164e03980750b46088c25b87ed0b26142a233c87d10fe1272228c0eb235d03fe1d380512a5e0a32054c0ff074e01440948fb501d606e4054845108ce17a4266948a88a302a407f8dea815302a407f8051151211447d6878f0f2a1e0c3cb869d28a6165e9ee957a88a303fc7da81b900a20e9c09480eb08ce312c02883a701fe3ed40dc8467088a1142233c20b2776005a228c051074e03fc09480eb1512299452a8fa90086335c228879708cd11468219264888b16f42f340a9815203fc02883a7025203ac9ef9297099a46ba054c051074e03fc09480eb27be4a5c8d7840b1512111403b82150152504443e83171e7a1e0c12582fb05e642da222c4b10a1a14243ca85972a3a153445940ff874e4a14228840b01fe43044be8367022609e4222847281ff03fc942879700164f7c2288101252e010426685bd191e102c08180512796407c350831111e6582a9e5c09b0ae6092c28480a9096201da647c40b11b6323c2f188ad0d164c862aa866688a34c84222c103020203fc942879700164f7c0a983a700a21144a06844506220be414380a9041601dc02084b10a3e13349e5849c888b407c22484d107ea0cdc1ee82a1055201dc02084b1088950360818101074e16f4020820b277636fc22444518872407c268869d281a49ac86085bd08a24d2c020540d8d3a178a9efc3a701de06fc51553cb8b7a133408180ff250a1e5c005805110fa12547c885090ae6407c58d843901521a842d095b2a643040c08083a700a24c849e584cd0b7a14249ef85430dce12729efc3a727be28ac0df9252a7bf0e9c077811326c54f2e8f0804104164eec80f84d10a12165c9ad8366a643040c08080ff074e01449e58113037e4c8480f92530962010410593baa643026c990801f0962092c0548076a643478499053cba50a1e3ca06879701fe040c3ca83a700a228ac07793630962551410593bb203e4e34abd945327964f762f78194a7971a249da400b820a002a9dac5a10a1228a4360529784160ce42059410a50b040c94b9285276a134480f53b5a50a0c4479e820b020213342ef85e12b614a5e07f83a700a203bc08992d72a8a4a5c266850ca5af007c10592091b6e005c2689264a52f5514258935b00ee0c5c96b40ff874e01443c1929725fe03fc80f84d3250a143c28695450aea12cc7bc8d9e81ff1e0c1d38051252e03fc0d381b9012228ac26780ef0a1e14342a59363a6b6488403b52ff847e0c4414652fd84c61d0a96cc33b06d14b5e964824b05194b2604d809706220a3458d8472a50b0e9c0288a2b0a1e14340df854b24a74d6c9e58076a42b154c97951e9903e4a428b6c0ff03723eea897c397065a494a83bc6d90eea1c3a7ffc8ab0a9e1b227c6c5750b021b1a799c5b117d53cae20588ed115937f633091829b5704049da4d55875a18226a4c9130c120722489c3a91775031e43f801b018e0cec0668d55174a35244898ba3280e46e42fb8b490bce1794337868b174e37f40e2812509fe36aa6feceff1b1e553a6d5c87d00a213e481749139e56033443f85e50d1236ac6fe8773122536ae3c589129aab35546d58f2b973617b42f88b951692374eafd8b929b573554066887f11d64b44670878b0bca1a246fe4d55974646e471d8b929a93033444a86452ad235d45cc4b0790fe1a2c5834ca39a42321e90a85e2922734cc5c941e983d221fc43e8a5f0e7e20843d38913002d31262f185e70d3a1a7c0668041203e20947084b339046207426f4a4d8db6461c38b821b04264bcc2a38076831351242f78c1a830f06240c3837c8f3317e45e3444397ba110c600428199462f62082c28116661e6452681050502239c5db46858db644ba082c2810d0a04146aa8c4898fb1f746d58868989304145264afb84361c42526c2810d0a16ec7f4869925ae069c6ba4105820a1e662938a4d05021a142dd8798949b149c41182810d0a32b4a308afb0c6e581c9ef42ab8032519a0e5c13b21ed041614088e711c631f45da82810d0a239c46c8a4d039616ec64382ab0a5203dc5dc8b9317660cbc3a88105203e20947c6842116360bbca638b651a9231246104d49870a30649a8828d0512) (ReplayFast.packedGroup 6 0x1b847618c4108160e6c1b7836925da0cdc19d8a09276e3a9c3a181b504c656ba753c6e1002a3a9c8c855e18db24c62697c78111da34baae1c7a70e7956be0c181a308e53d2640580730fb621ac2a18f48aa1f1f6c2d28866a93f4cfc21a8478a9172f743228bea9e3b205c40a80149393352c29386930b7618b40ba881f0dc227245678f1d18825392675c6e119d53d263708f48a8e330443148c12a8372f843b08b6aa6f32ffc3b08b76a6832f4c3ae8bd6a5af0b0419052159806543c5b94495892a007c03a9214a363089c74251af976646ae3ac8b649027204c83342ab80a20aaa8d1c5b12519440626692d6a00707e40039101069e05a480151039e0e1f02878cbb91756520c2d88f4d1d19407e4e08a609f530e84028878f04324d8490495791c0a0cec259941a9edf04147b787b90f6e4ba403a92dc9edf04143f087e325ba4ba43e04f37820a0bd496787c10fc24b72784c69f0d3a005253dc78d18c20e8c5be8385247e0c9443f887d13324b447848bbb17723cdc5c9949914f6378a79bd2d117722df44cc8b4b064a21f419f833d06b202445d6848f17561c3c38a87c303e23a346d68e789e1348fc43f85e30bce1a345124f05807200ec59b42e991760ba445f4e358ef21e041294d5f874e357a6f2c78d1a3137564c1890d026e43da6e3c58f0c7e4c026acc58311be462c688cd5900291a6668893530d161a6471d86332a69344652a8d450cc610144574cc98db61f7c455870f050b15446f240f1915e198c49d40c58c6623342c088ce81870e7c68640958136111a049ccc9018a025407888d511da024c19b8401050a461406480c31982111c4ca85e499930cdc07885bf1b990a1614280f1003602544758337080246ac03a80710cce527a142c09511aa0d62062c0f100360cdc2008d11018a32548d540f1812a23544768093066e10040788369230a0f746608d69055202442238995034e16f42f240f1812a0a141e380f11b0623544768093066e10041d18cc906da51c48c2807300e20f74ad782a9110234b62de809099930cdc20082d127c6087c90783dd2ab2332400f81e5034601cc22387c1013614aa142c0f10fbe360a078c09511aa024c19b840111460d648d1828503c20b0c04880f102fe34b41b486dd110e3c1438740f1812203c403b8369235615444438dd4812b371c1e380949b8f10044578b2b066e006c49d8d2d80e205fc8d54095880222b4457855516560cdc8d182c700ee0a140bf81e12355024e19b8401074a0d9c1b483c701de03ac66482c300ee024c4568555115d024e19b8401074a0da407783c701d633241b381e1058623b446a8093012e310404886e700ee0264474851f0f6e20ac30490db27c5024e19b81531982111c6b44091812a024c048801499930cdc2009341241d31e67d69614936b33fc4e089b49657100466f4b238e125772555c8e114cb462c935801508763cda524c7c51f65290e3458698882310444564a1786a60d3c0b482bf05cd267e1c7823124c124b66dc88050ad21cb2448c7df0db6440a022c04514a90c4e30c853511310ac61e18f4f05620a4a155c5a70f2a143a046c31d0f2a3dba022cc69235d00fe1508f3e804319bc774401998ce1e2c01f8888802f1e146e34015802e006400a8a6500220084155804511ea4c2452485f51486023444640458032005400b80111e1216eca458c790d4217b446e8d79149100860088021008a31e42f88a43011b0eac59140458042006400a801700223c242d7948b0cde407c046937923622c8c1d58d33234a290c44885f5064e292445d8cc90f1629d459590d5142d00fe44386b70a1d0086008888d0042006400a801700223c242dd948b007e407c63c86a10be23c8c4968a42804323e459140118022006400b8015007e407cae180450042522c3378a650bde17dc63c8a4326f246c48188385025607145914045ab86004400b8019002a011401f901f062629942f785f318f229247d4948b0f0e1e5450a866f26f212fc20c90f100e6267c1c79030942b169c284499f8ff23d22189d5c3002e006400a831315562922189d5c3002e006400a8045007e5782008c01700320054022803f0e8e584459580112b861d5c3a89600802358445958747002e006400a8045007e0044010875314925854287899f291500460088a49002e006400a80450e8e00fc28785a72c22407c69681c90d4217a2008d61116561d1c00c8017002a00fc3ad874d142a38d41898271247e004452188f50bf631e2b08c015011a005c80f8019008a1d1c7d48742ac030aac52495e18a1e169c53285ef18f1575e03882a1216d4b1e3f192c6aba72234447879312053de60c0866a87c713549328f79003e124c710874318720bec1f152d780a20e84081810125ae0112ae7cbdd0c963052020c103020232ac02055c98bc206a494855bf89024a440d485e6ab770f8454553cb867228949db93caab63179c79d81030d41469e36c91a7202156be43e83ff25a619a43d583dcab57014442288470a221c3479e5395a0a2419c081939494b7102c3f48a5aa9571544a558666ab471afc363817b038d568647c8f9c9a7334e444251c3a3f2060437387170aa212448e18076ab3f2c940828b40ab3b002405a935f143e15962b28514985722646159080a2cf44848b3559187c218a2ac5c6e11db5))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e045c285ed16fe56f48674537a79614dc5d750459ee6015265ccee313d6252465c8347868e176229bd3cb280642fca0183c70cca411446a88e9279618e41d695bd18c2182429b91410ce6415a29bc3c72282415caa194d70b6229cc4e1861314ea39ec2f68ae1153a2f0c5e286cd14fa1a9c4a48563090e0cb429b5403a7962eaa223c3dd07ae068c2235045a8064112ab3cda11f82555621f843d0029411663991b72089544e4128f08a9a3233ca17c2fd087e50364118014a80731cc8db92f8a7970f1c135866511da0ea47b98ffb25f14ed699f88ed2c054e263398ea4a6cf0f64a68817500ed101e1fd8731184a23b420387e526cd4c6e99f83d8a4830fec1eb5207864e4902276d40d180d081e36c8e050e22154c903402f8ee649745fb9073175e2fbc5fb876d1cf645241a186eb09c2093402b8e8112f62ca45768231098e39bc396887310ea13b41828307005e2d4c024838d04ba379ca178206805f0e7c6868bf71d0227ac0178a8917a24c6c06a84e50bb14c6e6c6839f139604a40df81b908ba03dc0808153254a30f45cd44ed97de2fdc73d82310e5a130c7378875073e34345fa8e8112f64c6c1c68b53005e2a249c481f109da096a9c4cdbf173638a495283e101ee0d9c43f85e6a63708c4740897b04be31fc12c8049084e07c45a98dbf1735497692a8bae9a2f16fc430809104924ce22e0c5c11a2d402e154900aa46318fc7a68fb2932f23ec4cb50338da640ca90cc43b08720052557c68d155d454637184db1d73178c3448e0f8bce57242f145dd9d7227fc48293cb10f616f42df8091246217743ba821324ba4ebc88f8711070a014c3fc87c30a1e16144228e5b22aa2bbe3b595548bbb3ae44ff8905279616fc2de887b0bba17a46f895128bbb3ae44ff8905279621ec2de85bf01224e243c180530b76177457781e70e6e041c04c819b276a383a577d3cb0bba3ae44ff8905246221ec2de85bf01224e243bd94030f061d1c2dd887f0e8a4e5c3fc8053012224144ff80990336069c0d08f93276a3b0425f852b0a12161490c931b110a293c67f92ef15de45543e29150a4333e4c1d988852432295c5278fef1dba33fc3e1883515dd500e4ff8eb9279621ec2de85bf01224e24482868b2ace35da918c5bf0b7a024443d95af1aee48c4a0193892acf0acc39b9567020d500e92e93af223e0ecc2c19376a46356bc6bb85bb17ce2f642df85bd012221fc43d8c1324621dd4109925d275e447c3a1871107661fe40f381070f864c6ca018c111746191421395c6a46316fc2de809110f648c49c4d2650e8608f4029523197fa304cad78d7701ee16ec5f38bd916b616fc2de809110fe21ec3bd878318162dd49c4874503ce077c083940319760e345d183b3204a4c6c4d08c111a6a48c29c4c87f0b7e1dec3c1805318161d1cad787f92712304498d8bb6a7132ff42dd8be717b216f43e286451d1a4c0453385851dc6142424f84bf14522edc37f807315d607c4917531b881623cc67188ad27124c6c79f55af8b7e16f443d86892a271a341e5c3cb00294f2e75c85e70bc606a49e58106920b2414a7b53cb867631ea684cd0900294d2e9cb87b721ae146c00a53358db21dd4240530585a2087a240c48125214bf63bb95e0997721fc65d51038dc2207488182b29d7313544ffc9ff16b63ae45ec4aef95de303a974d5af17c13896370854925ba570a50dc6732a8d11463c0839b111d09fe3398bd084d32f043398bcc84cf30045f6867317c1098e8e98aac80870e6c50d80eb0086024419c934a8087136c50d80eb0152098c71291870f4a1b841cd8267103e09a43a2823d0086149413ac46706cd099e370839b04ce1cf43a2823f04ea11446c9801484cf02a41318e25230e1e943d38821002a1b841cd826706ce21fc23394c484cf06e4370839b25d211cc13f874304ce364a13fc27f1b254ba613c92fca3e710d41eb4a1b8dc20e6c1b78a1b037247cc13492d9903e494e4108014a3e7286c0dc81c50736098c71292530a924c1426e92ed07361b8400a91f310420c4411f957f186a0a9c23a88fd020a05549db85bf1b56544a50dc39b04c63894929854906de461c98280a90f4a286c13b812c94370e6c96c8a1a84d31cf41348744a3e71b848d68c350029286e1cd847325da286c1b451ada5d20bd48c8c4350029286e04886e1066e119c97487c114363a9e0d381269c4b01cc038840901de4fd43fb42638736102c131826d0fca31043f381bf01de56cc1b792ed066e0cec0488e2511b6228c0c18ea708e64cd40d1844902b214a461a4ea7862209e413b8ea70342048a712c47d08ee0c4413c8277235a3a9a228c23f04de3c3c00a444580ee199c18b960a84db21f437186e508a225f2131ce25088a09b4205839b23e615549c4836f06d24bb4929887d276e05ec3a1826308f938961cd833b12fa03b46204d2f87222d7a222c40b073634bc7128367041602449db84449c4b21fc19c93b70bcd34be205839b020e069c0cd847304f20d9c43f93ca84db34bc13688f30f063892504c5c30b820242136c8a308160e6c3708c41232203b413683671102082c2de8a0884db3104451919102ee03b43708ec30fbe1f9447988f108160e6c43f8339066e28249db8ea70e7a1d0c04c87a7093a1304798847304da5852ad7c75d17c93cc60d58f30a323) (ReplayFast.packedGroup 6 0x11840e191f7147e19ac1ec85552c3139e63ce85bb0e8e16fc696887f0b5e21ec3378689002a4c7494793bf0ff23da40f88d5128e652b49c686451cf21c2430985131fdd39e64fd89c31faa29cc73c88bb172159361298b9ea7534ffc2308f7927514c76151843307be4c741eb564792362ee2b21cd2d10fe21ec45e82a90ff2570c04a8f5cac4b2d142fa8b66a4cf0264933560d85fa00520e3d533038d4a7694e8b5eaa932e04a66c5f516fd4e365a38b5f261b094c5a452b19ed24efa0e3d3112542071a943ccc71755290e2de8aab25624e34aa4956d14861a2c98692870c665332ac3c6cd21e9004e444801311194ad634e92b4aadb2aac88e554991be44729c6d38d1556552446788df1de555265558d2d10fe21ec34f80152a922334444888d1ed209f41d755498d3e4f3e46293bf9a5a4d24ae153bb90464ede4128014a68f16fc2de887b0bb61a7c4629548a563062c46f90e8a4cf137408385e8a1d3314cac34d5196a22f8c5e78bbf170635445b54f1991c216fc696858321761a2c9a380ad277d3abe93592189ccb39945ee4c6d8bc6179c0d48eaf25621a8213dc78d25a2346c636827b0dba318c02a960d0fbe421438784b509225892631c5bd003e007426685e30bce06a46314c9b8dbe4f3a13dc78d193609ec78c429b85362df213dcc6d01be07243c68d1b25a23dcc36d87df210a1c3c13d8fef096e4b7498550458f1a346cb0683a32089326e36d8c9a9cff31cc46a81d899371e3419f93bb012131b636c8c6d067e326c04893d11c4708f466b4c9b98da024c3c692d10a6e1b6400f85bd09b63884b2086d921d21f7c25a8e231cfe155a636c6d90f1a326c8088c6d1a5a590478c4c9b8f1a135478c48e986764edc8d444e797722eacab68bae81bf037c2738baa81bf50d406f92670ef2139c5ea40df91d2024c27380df24ce1e4cb218bd316d22d3c5cb8f110d9a0e348bf8c9b25b523a627380df24ce1e443bc87930e8e23a45de8b6917aa2d3c5c08def1e221b341c98049064e09744fb897891d3139cb218bd289cf139c1f284e7286a23a2a31cd031789500e3308d0e83db327c0f65021915a3bdc81044e789ce3e8ca3188e991d2500aa31c4e711d2377a681c5f516ad1fc62fa8b4681bf593406f85b10fe250d45d647f181be16c493387912c9a592206fd2672c9a590caff879311d22eac06f8def073e102c3f888ac81bf499c3c987792c9a59447888aa10f22593c96f874711d23feca31838d009209744bc80df0fb23cacb2340dfac9a2c84933879325be590caff81ff07261de4b2887912c9e21dc4398747105a22546c38d8b1a061bec1a78353094e0afc06f87d484ff09fc5e7565197c616c45ea564f977e16c45de55ff97c216c45e952dfa5be2daaa31cb4f0b622d4296dd2db17b9139eb218bb124ce1de45d992670f261e4464d8ba9112a139c5be8add16322d94118838728c657fc6c852df8b622da2273cb7d24ce1d1c3c98791175226946468d4f1342361c3668b6504624b7c0ff838704ba139c87d564da4ce1de40e4564ba07624c2b24cbbf16a217d45e75647970616c45c040d381a60242491c923172d591621d84789e673ccc5ee4285850a22aab21c78511d23322176c2fb05da21a2b20c77f09aa30e42c08e0eac7f237c34588cb0e6a17a2950d31100e605ec950563d838a23ec23e55ef8f0e57bab1dc2cd1e7d4d9e69a89c3113a18541f0812f07b54abe2aa91f926cd293679f840d255d00d63ef86db154600d4526562b867258aaaeec3a12bb958e61c6928aac6f23cc45a562780a64c2a990c8af264222b27bac8ed08163fe4795893b0fce3dd234cc8d525a21e2c34c47e58fca589aab3cd2d1b992c8e5919186a61731e4b0a85e30bd2026498549258f16249426a911f0aea585234ac4db0d29406e00f86df203525a64b48612a0271c3c25a80769cab1e3472a47f1881636bc3f888592026385a810c8ab204222b2a55c6df04393b4e36c8ed296570c7c4354a4da95622ca007cb2b0fbe4b9466f800f03022932076c0ed0121502671194de89eb13d4a0446278d1e189aa9ad00126a61a2c52195671b4254d2b1ad18506d158ce1d290daac6323b46a0562f891e469ab16cd2d1db558ae19b833b25e6124404840178db6005ab14c47708fa0bbc1904f7582fe0e7c7ba8e16ac4f1b6c3ef8cdf1156060403b82cf2386359ab12c6db0f7e3fbc565933b0a6e386a874c6e10ee63c6484287df01264cec38788b328f214dc87447e58fca22ac4dfcc9f11231544448469187761fe414887bc8c4f1a4400a41eb8c4e33040f589beac4747242bd87b8a2cb163c8b2562185521b6c38795e12392425ab0fc1731d81587600f801b284a1cdc388561b901e204400a56199fde1c5ab08cd2d1ccd57d647588aa9e9b3d3444c47fd8e921ff4afa8834812b026404a56039a5a17926ebc3871bad128e48684a318b9375e1938d031bae31fab00c33707b945fe197917f1f79578643d95c98f7215ec3df4a07903e281aae1c87b0b7a16ecad7c7b90f8215242954d2d8b7e34b2a01cd7925f13fb61d5888e9ccb18ec5f541d992263dca05ec6cd094a12ac0158e7b0b6236943fd8a7d129257ac45d81d914e6270c50f8613017a158c7f64dfda5ca37f4078433f867e39929e5cbc717962f0c1278bc48a6f0f1c33280930a6e)) (q (ReplayFast.packedGroup 6 0x10842fe8b4f17564cfc13581bf064211e2933c14707c20f6c1ec8bab054e21fc1358635064205ec23c5225820a2f7445f8a75175635cc135943b0ed62da282ec7c30a521eb47cb83df07ba10849124f418fbe17065fa905d18210f468c3814707a2402c0c08f4087a3461c0a385c11f2e1f8c3ef949124ce02448fc817f0b860f421dfd187028e1f8c3f083ff077e402c3d6927b0c6e17042e18090a4f7461c0a387e107fe0cdc66089951a97352c00a43bf8db60efca8f5267a9225184293863702ea053c03b8519012147361ce920aa3670714360491f923e0052671c40b19c622b40bf8c408b9721cc44c85cb0ded46c62aa847708ea05ec1668076a2071b845679102a34f4ebc9ec518985de4dea8c0cfab1a59328e20f8ca29d9f2ed45eb8ecf178e28bca6a4f738c7e4e22767c19f1d9e07245f24ecf976a3fec5da83ab1d9e319c5fd4ecf976a23b460688f917e218fc76783ab0212067c6018f23181e0c9c59a8af9156a1b347b98b73070e1d3c0ff8adb07da0fbc8588d871a6a362c4fb81b7216a400cb2550b18e9e08c44bc89a1144e29cc12c90b9045e24b4a114f73976a0eac7b9506184620e1c3a791809d9f2ed41d58f23181e2e2c054819f1806319c68691a517f630345f886cd0ce63b3ca2d833707ea4c0c303906127c642c41fa960123e6054a836c1df048d41866df8ba11d9f3b3c7fa4f83812e111a767c5b117ad385e53988be8827104c70b4db5864e07fc7674359886e11da0cfc19f18960d646da88df17e2535c5eb4db5833e312c0c5835898971dfc82891f70e7304049bf4359976a2f1c5eb8359234a53521accb8b176a35545b9838707563434607956b0e7210841ac4adb9b6a0d3a1accc0d16e60e1c02b83ab064e2f1c5eb835917ca19142f68bf111f2071480b847701aa0f8489a4739976a0eac86d8bfb1a1a30345c58327178e303c0cf8de30e720fbca5e8d35125e342c59a8af9156a2f5c1ac84a917ca19142d88e8d0bb227dc3e791b28e7334d44978d8b166a2be455a834f113622741a881f90a8247340b58e3913ee41545eb46bb9f061ccc8304699803e136c8d3419f833e0eac5da45df8efe13546cf85bf8e861fe48d8419f9a5a16fc43f887b15b6067c08185df272e1d140ef81e70d32312c1b5817d18c91a665e38bd70e3617b434c419f95b62f1c5eb8d5500ae223444785bf283204a409580ef0e72067c2f484dd0e6a4efc0dd94d4833f16ec43d86bb033e4624ac690d30d411ce62df8739189617a423486bb2311272691f81c920da2724abf8014a43f0ea4481506d8b76040c83651f7ac82367a8f8ccff252d476643e88e9867223a27c1c6e30dca0242759c4db1c410d8e0be82cf06c610526ffc3ad0b2537d6056943517522eac2f6841e85f30be41244da184aa4daca56441f815a16ec2df85bd1a5a21fc43d86990e36107c7fd94350756434c47c88f7111e065414b805704aa50645cd8103263a0aa400a824903de1c24af0441f815a107c6d091fd1769368634c841f175e2ed4666878516ca16bc5d58ba916fa2ec419384a90d9a07fc4a38a1921f532d6081868d0bd1326e00a81030bd1290e46f8fe8883f02b420f8a43236e23ac5d74a43883e20b434c871b175e23ac44487e50f39107e34c8baf105a02b42de8d2d1486107c446838519361a2c465868b24d62ccc988811b0bd1326e696882d0b7616fc5be832717761fec1298b65172608c474284211d823eac8fb817327ce3e0c361441f96fa237c69685bd015a290c416871b10f60c9c5dd87fb04a62d945c98231070e3a142108ec11f5605cc291947f083e359cb234a43a36e0a5c46f8bbb105a1c6cb234699815a1a648db8d5517de23e45d946999486326c65a80df176a1a6447580df16fa36845bc8253008a2d8a6d0cb7d064e1a64475888d070a4b443a38d2d039a16ec54c8add16322eac5d48bad1776412c25481ff008a03c45c983e1243e47c46fa87c90f8e26b436790051e9d1a6647592d101be54d434c879c996b326c5218b7d16ca02b46d08bb5196a2ecc45b8253070e0c9c2dd85bf0b7a34b443f887b17562ea45d68bb9172619143918bb1209637fc65783e103e23acc54547238eda12a43914e79812a5564ae14dff8ee632bca1281e12ab23b9a65acbb3196a2eea6d0ca851765344e34588ca996b2a144cc868b11be32d4b1f8da102364c4264dca43175d30ae04a95c2948702b42dd8ffb286a0eac47b88f915122fd44478bf1170a2fbc5b687470ee630dc5f687238f8a30aa230c3a90c110f2e0f88cae852f1e3464d40ad815a43a20cdd28f253e095493d9134815b16ec2de92871a6623e444683a9052e037c3bc87850796137c056868d002a066c11280750a561c8a0cdc0151a5a21fc43d92b0815b037c47c8d330b7616fc2f480ad03364d0c36385a510ca3de468943cb8b7616fc04c86890b3e041c2f486c70d7e15fc23581c30cd615544364297a50e23e444683a91a6616fc1e58e3b0f3a290c14b868924cd0a5e9c68d2d10fe21ec00a824103de528c14b85db1e7e4c4423091d894870894b098dfe87974a1c47c938d111a0ea46998a430b7e16f443d8e792ca6176c34483caaca716fc08385e924ce1cd49df538d813206f434693109cf31e742dd83850b7e16f443f887b020e39e42f48e9109be15c422a86c70d7e) (ReplayFast.packedGroup 6 0x63c3588add16ca07ec7cc4005a51e550456d81f10f864fb406a80271d9e056c6138b9322f620dc2c685890d560ad462e89171f0225844c4844105ae43acae6944b031e04ec617861300060014562444184923c2443088d30882463c583c19d0305218641187a9002a49bc43f8dc289270cec249406f867601bc249caab09251c865d685b11755124e3c590dc80df0cec0bb86db00de124c39087150966345c44047218fc6461c3eb870d043a1c8441184d1195a49cc28347218036007c430801528822c1a249c6db00de22042d787d702ee223c44488e1075e3b3c1c287df02620cec54487e10f863e84249801b003e218420f8bad0e424b745998cac8e432ecc5dc8b7d16ca2ea47848fb3064e371c2f48a61251a1c8407b931689273aac249902e80df05dc36d887f067a3e5c817848f096601bc7d785e280df04c43f086db013620947088eab205e54b4248806e960f04fc7604a7f9c962ea244fd541113d0cee6888d5911be461c3eb80c5217a1a2c950417782ee29fc58395570676497c02b83a5230e03bc447812d02f22c8a19dca7f06720cec048833702ee1f843eb8053155630d48488ef3096614428c4d2c1169142463c58ef29f6f2d2c1c68b6494ff05dc3f086db2bb6220453f83ff1f6e34b482ec6db04265794749944504913ede41288230f52005421f83d69a23237c521843f087a344253fc6db2bb605dc53f95df110e0e7c3f081310db62204062924f1f6e40f446688cb0f8206ac9a4503d9a5a22027dbc6db110220943d482491a5a084c0f74f41904a189a53fc1771332223c1cf8a7f2239370e0f78d2c986b16b42b98633270929fe1d28a7e82ef30d436d81770fc236861ff962d066e1b6c15482131a8f3eaca228446986b05dc19b839f14fd05de3ef81310fae1f0c0bb94990e132eec5dc815128ce2eb20bbc39f02ee223c3f0935b073e1f7c3eb878d1646247a0bbc7e126b60e7c3ef81310fc6461c3eb87c32ac61e2c3c6870916460dbc0bb962911f230d46298bf699ab2db481e8b68986b2a2444c8a6119fe558497c827e94ff577c447491f982a2e946038b7716ba53cc19795032c710f46a008bd482a3431cae3414588fa462423b4131820a051409883d102a113f61cf90da860b108423b4131860a1f5c0a281310f8613f41e88a7f0db63e1c8f0891f1f4929fe0828c051816304c5d18bf30ff630ec5398d3524522f6248fc4b314fd1706ae78bf687a30c1409887e307a113f63ef81450b810f462dd86db07a214a466a84db2886528c61a43d18db63e1c72f91dc860b05141e884fd29ee1f0c3eb87df020a04c40a284fd060a247c6a383bfa8e60efc6b0cba717ba2d7c5bc8b910726038492343bfa95a17c41df4d478fbe051408287d7060a182490f8ce0923f2e6c5c28bf516a62f440709247070a436a27ec3d1060a04143ef87d7028a04c427e8d47123e513a6a3c1051a8e352e800912b1205351e082943c923f13f43eb8145026204146d044fd87a20c143ef87e30fc2476c27e891f1a36304248fc105123e3524609491f828a247c4e48bf2923f247c4e48bd8923f1f0c3ef8131028a583c5308cff0fc21f8c8ed86db13922e8c2f68bc91dd219bc2dd926f0b873b0c48f44fd93922e321e8c145026246e40a28883120a1f843f187df060a04140a2825523b61f5c7d28051223e135440f9614860b04143ef87d7028a04c48c387e1060a390444189052122450ca288751110623f43e184fd0b8610841e883a728bd170e3fd88bd2b8e29ccab48d352466453c91344fd8ff61d44aa0889b184e298467f88bb0d562eba1e8c7c3037e55cc23b830107c246d2182c1050fae0514182815118150c1608287df028a04c40e48bd91822304c5d18c0517e62e343fd864b281d07a68bc83051f6d05163f194b3230e16ec9b9868103d218c42948145012107ae90480ed06d107a60f481eb0fc652cc0988105230e1f7c3eb87c30b761a04318816f0d8623fc2dd86810c62041472f85e5167654042f186c10b0a13f49fe8385074e51cca1e94ad2a320f445d38b9118120f9c92387510ba634e21e8d28f07a22d8c5cf87fb26990f461298b611b862e220f5c7d70fc652cc8c387e103d6149c2dd8681187218c42d5919a877f4c345a341eb8fc652cc9b941e98fc652cc8c381e90b8605146a341e98fc652cc36d81e90122488c294933103921dcc3fa8c3483d307ac3f194b30262461c36d814103921dcc0f488810c560efc40f935714bd07ae2dd81ea877f00549a48c3483d71f8ca598d4682630f1c1e886810fae0f4433787e10f863d040f58c0b17e62f649148a6119fe17b45e48105182622fc45d8421176e1fec0988c0524ae3e5a0f5cf41020a0f4433791870f861b6c1df81eb22de4fe20f5c14707c2402c82e81ab1a96565c00a85bb1ac207aa6a5c1ab07c248946608d4aa44b187c7cb83cf0f820bf4a2143bfa30e0f440a38421077e41761f083db07b23e5c1539442877f1b6c3eb87e1230e1f8c1df83d10cde1f7c08288fd1e8241743e1889b14ce35cc86686db0fae1f848c387e3077e0f4433787df020a23f47a0905d0f8648941c588850bde5122912c66f24ce226c5308cff11761fe49125267820a4fe2912c5f30bde447c5e0505d828e04143e18bd717ba4174912842124ce226c5308cff11761fe43e082a717a2))) (q (q (ReplayFast.packedGroup 6 0x6842764f91819606840a94f79837a591279bd3fb2b4e189a18cc319256536e671c8f5104021bfa04ecdb9100a0272779ce591e8d3b261c58e79864e42e2678c80519e12916193838b07de291469c4e7599d631f47834e4b8efa0c74909886b11f6442a6edc1c511f6357a378cb9312462e8c1c5839129122dec0548b488baf1bc42eb49239726392c73a89230efe2e546ed8b969ceb2e5c491877f172a23e49c84461a002135447c930b08c2014a725cb931c962d245cb8d33258139763e18f72924b319c49283a900a5335e3708cd69c972e5c4918b93160644aca024e338efe1cfa713c6e10efe16ec8fb4dd391f240026b0c4d52abd248e5c989231ac21e2c6998dd29c23130c3964dd3972e46244918dd31ac335845c94df783e2005a6b0cb95172e35845cd88f91bb73fec6ed4dc38f0a3332491cdc3169207245cf8b97173216c45ce86cd258217d45ca8df716f64a3c4a38993240e248c94495a10f2e55049688ba49bef46945c94dc39bee2e7c6e18b929bef2aac5c94ddb8bea2d226e1c3ab1a1a2e94a2d88f7111935862f68b969a9323ac8db472590ea1c941bf4d478f1e55e268bc6cd1b6921de0fc88770d4d340e3b995d920321c3a66ac75f0f9207f480343e39ade014c3bf84d50a1a0f8c9854217842e3cfa64ec68d020635da639c83710761da42c84c5f9f4e261c62f4c49865a03741a9487790e621dc0db44a392ca1be437b81f9094530d637186e52a892cce9198ac59d92573253dc4af0bb1284e47389ce827b04f4069410b871a042a3fec6cd0ff9272e40e9102852f007c14b491f904a3cda44fc1051a9121862de8f908e131d24a3a4517a76a1cc20acc5bd22a1053e3a48c9c8287207473a40918286024209ec13d012105260a4809081d303a404840eb81d60242079c14f012103460688090819b033404840c981920242058c0b10121007600e80f282a700740a94157803a056200dc01b02ad13b600d8152820f006c08344e396d619145b44493a9062eb2231d1872bc111062f485e70d3e1a749df4417984222143ac8b728683166c268850682a33dac27640c78fbe031c002878d1a361f5cab6878d1a3605441d48c6721d105464818c7321d1031e002878d0262461c3ef87d70f862664699888f12260d0443f8d2d1772105c15480c702a1105ea4c8150877f3e5c6e64341800a1e346998a7b1b990cee5c182531731066e0bc816f201505de71985d880df3b3c5ac40058f861f5c0bb87df000a01bc0cd833b0f16095463395fb1112115c1a084631f5634b420b433b8f1634ca16bcb6b1bee2f8a0cdc19b00de00143ef813102ee1f8c8c387e10fae1f0c19d82d7077e30245c88beb16f22f743228327070e226484a8c7e877f0b5c0e188f90882094c1df8bd5178a2e7c99f96290756340a220cb8321a252145c043bf85ae0efc3fd8ecf16e62f5c5f280ad070e0c9c8998e8c877f23e4ae38639067d0cee0cd80050fbe05dc3eb833b05af30545c78c0716ee540c16b433b800a1f7c3eb819b026205dc3e1825506762a2466a95c7113243445338a611d0233fc45f8327070e31fc942419b877e11040cd90e886770cec60a419b833634cc037419b88820efc210806f000a05dc09887e3230e1f843ef87d70f86066c99f90e90386529c19082eb11f2472c19f419b8842124c0cd8a130386529c190809b0b564a84364866f0c72247c6b08ddb2ac1066e24983e11ef205e4271847b070a145c544819b123d145e9d486c90ae61b0a271cfa106020c8404d85ab0d9252eca5f9519236a247a220c7d7077e3e8402b842100de00140bb87e3230e1f843ef87c31d9e06fc1d58441092655cc23b830107c205f480b94bb297e46d4a39449391f2284a220c3ab267e11cc19082eb07b619a44e543bf80de57ec1df842100de00140bb84178f161f7c3eb87c30db6319c444846311f209541a08fab1b9a389c7cb43bf8f161084037800502ee1f7c3eb87c32bf634cc6338d2d04aa22242318fab06830efc5cd433f83863fda19dcc0f17222de45e68e5d22ca2fda037c7df026200140bb87d70f8601bc08042d7864e0e1c94541019f422ed4080870882a3431c5d694832b8d04060808bb917762ecc5d687fb17562d945d494831d1a08c49808a6709c6145a037c7d7000a1f7c0bb81310f86054424f8bb500de04065dc8b7d17762ecc3fd8bad17562b7454c8b650e42520c7468755085a0c9c11883871d4a4a349808a670daa1b4c84e89eb1d0224342ec80b3166d01be3eb87df02ee00145dc87c3026201bc0a884b31f2e1c3436d833f1102024408082a907c2351a0a8c7d70fbe05dc00291870f8604c403786db0f1640bc38a81e303c2031c5dc888102020f8473c8faa8203226c5308cff2c862eea063c4212c3e54ba037d51917762ee4aa09499295a226c0a8940114c21fec8f8400582ee1f5c249888f111223841d78ecf176600143aa8b64800b01bc249888911c21f5c0bb888f075e3b3c19d87df16fa2ee4aa087c302622a2444f838517562ebc36d928f15b607c438a8a61138226a45348edd27da037406a84170cca461c22085c9000a1fe43e18131113e17b45d484b314d6284453089a9251e4fb406a8027230e056c3f086db0136025c16b852b277e1f044408291054a0bd4624834111a613e408080c70cde0494ae6944b035e) (ReplayFast.packedGroup 6 0x3b8c2b58d63099207c40fa89d114c6243419a89229db31f145308fb303922faa755c7f92c0d3a2e12a89229b2b2f745e68443229509467fd88f70756436c8e6807304a135d607694d888873aac60788f51b2a3b645c881c91e663aac6078c091aea2de46e18c01088607fc3668e8b21f53b665ee8eab181e23d46ba8bcd1bbe4db2755c82d1aea03346ba93b09cdb06f4a534db7837a527a6bacd751b6e2e448d28bba9bd3147c24e41a3834613b26dbcbbb11121e441f28c0f1b6e30047368c0916f23054a788de89cdb1dfc6998bba9c232b4c1f14de9982a0d0ca4a8db7a17a35d647c8bba9ab32c0c1d581c508f611dc9ff82cb00ee06040be86c9202e141402b4d2191f209522bdc7b90f7e15ec2954d19808a54944914d1191f235020d3c73d09ba179446981a71345090643d8d2d0e7a090439f4cb5873e3462650d503180d321652b8a4f191a33fc7218c3b25fd31c62de85e30bce1a3497d46998ee61a62625c3e71ced31163b9900e98570954474c6e11f0e4784474852909b632142334a4790161ee2521c40b028a0d9a08ec0e7000e0472520c5150c252666400867b2061237e3bf8d9f10f6312a3e4c7c91889221e34586c28fe71354443408b80ea1fcc045488798721b643ba95be8e6b414408193350bc50906120939c8e67232c466843d1e11118e7bb872c883709541e38922874717c403741018e66136cabb40cd8202490c3a38ddf11d60e9451780c5019a1bac91f963321be015c2318bbb018e1b6c39a83a30836084c10d870b1e8e01dc28f849d098642a494b8a751cf62ecc650872c883728bc0808ddf11d60334b1990df0392118c062949917762ee4063841b074a1b6c39a83670e2e4784a3c8c29091e549c2f186891055106e1f0841b0436423416294790f7a1fe42498e988e6b21fc2de8d2d04260d9ca238d6688c758cc91f80c504a30cdc36d8dcd1a5a084c154905d1ed2118c41540cd820228bc0668251248603144438821103e1cd465a8014910f1b8435dcedb1a5a0aa46158e9284a303341e3810124861d1c6ef88eb145e3b3c062957b2c8e04a660a8c011812110c5f586cd0237191474b40cd8202490c3a38ddf11d63b3c0628923019a0724abd832f023630546008bcd18122fac3e29586823703340808ddf11d628bcb2340cd8202490c51780c51776033443d86ba819b0404921878100ae377c47589230e8e0e945178ecf17622ea45b28bb917561f1425480cd1dc627ac74081290dee4094439811a819b2ee45338a7511323ba431c84930cde16ec6ba92231f0e39a40664129975612a477189eb1d02401c37b825110e64a9408dc0f71aea04a42498e6c820328bc080811b110e23ac76c88df008a2df471a8922808b23ac02248df818a4102443ca2f018a2eec080811b145e221c3c09646910f04040628887124651cc5dd82531b6d221e351841f0202046c3ce86bb29c23afc26d85e30bce19bc340868d1a124e5ca5190d70f821f0c28990f11759046e69992d117720314351841f020234cc968888f1d9e346c08d88df076a221ca0f48dfac8e221e0ac862f8dc2538208dc3851d9e248c947949928e6046c2ae87c5295d046e69a8de31775040608d923f02021b640ac86a3083e3aac65781e3110104069688d33018a072408087c30db649fa08dd23f00ae1a8c20f811b11f2221c1d180f70ee61bac351841f1b9a0c945be80c517761d1c863904b16ca08c41c3837f11be26943378c8d1c22178a1d1cde90bc9046e3b9923f00ae1a8c20f80c51ff6046c6ba85e50bce4fcc3448e911482137c00f862f133207045218c7129ce0e8a521c7c31a8a04024ccc1250d9205fc00e462f8b56153c03a8c7082372234351841f02362664337862e93333fec5be80c51ff648fc3b980f7111a0e141938bbb11bf550c53a8e8106fe32845d943a3924654945dd41c78c9224c2062c3a311be071c44683ab13321e2c6708dc31a22290c06386db018a4b3c69041c79ab2071a317c5e30c5e4c420e3c3a313321e2c46f8ce11b86344452180c70db618cc9678627038d1ffe3ff8a469a43189c00a80992a65328e17e94d28747466c46f868b111a0e8c651809909a2166c6f88f8d0bc6046c78c95a299470e8c345899911be328c6909603119e3c64a20930e9947466c9db81a714850e8e46f919b1332472c34583a31052209cb1f8feb00290e8e46f919b1332472c446868b0d461e741d18ca2a3971a2c40d881910960054363819d1fd1466e46f8d12a31f2334465843d0c4d1f960de8014801f003c3f25189870e0e345a35165891e40ba8a8cb5101c22f3a6dbc8b71c6e2e1c5c587c51b6e15748a8825511f23fec8009549168d45466db88b704aa2e345c58b870f8a22dc71b8b811d1a2e0c6b091018be62dfa6dbca671ae62e1c5c58b610ec236dca1d8b8c9b6f34d41da88b71c6e4a3c213825516fa1a8c47c9001111a107c1c28de2958b2b146264011899a13440289101025204ac07581bb041636dc008437786ee27da881c8fb063a169c9594fe18c923f821d8c59f0761437631388ca90a706f447d88530b4a527a84ac2ef00290ec647283b09c5f23ec78e8e2f1e3a005418a8868a123308c2f347399846179c2f181030e721202611c87b184634b2020c4db09ba010280ccf1d10d53fde18d80769f5f189c4684f919f22)) (q (ReplayFast.packedGroup 6 0x330c1a88d5903e203845aa87730db238146e99008833f164c0e48d8b1a6a0f9c44a832906860ed42738bab0d4e54a45da877911ea224c1c2835115c603845b2819f16951a9e0e4871b1b1634d41f383b51762412c36c92330f86311438881f11fde3ca4a3c838518cd164e69a88950b26124c62645939a6a417c3778d8b07ce23e42c98a2f0d4e0e141d48cc303e2356483587730db238148009009995e007cb174d5987ce0ca41a88cc306862b8c81f8dee8d4f34d4377859311f20f9c91a906b2a52402469a83e717ae356455a8af90c8a1a9c450506b9a6a2a2c5e9459391f2362c69a859307562c0c91a877917c254a45f24593979e0f9c1948b5122a244dc1a88b6b070a164a377cd8b1a6a1bbc5e78bad20be28bc6258b50a0bf2254662ca8918991bbe3778d8b1a6a0f9c1a183b520be2eac5e9906b0f0a44245e88b03169e0e24662506b916e225444e94ad1a222a2282fcd3507ce2a2a377cd3507ce417c5ea8a8b17c51a9e3e787d10aba26ac6c583e706523ff435386cf0dde401487b90d9256d417e1f38329049e1b344fb87211ab22f3c5f2905f04e24b7a82fcd8b1b0e07fc3a7905f06a9356669a85b117ae313447b85b11356362c1f3889506520d0c1da8a890c1e0ef413884211bde138c6ac8f2907262d3a6fbc6e1148d15762ae8b20998b37dc661496f849e3184596495fa31643722aecd35189a362c325864516522c94acf895f167207244b780e1161215745968dc3247e094a2aecd8b1a6a0d0c0cf8b0d070e2b8a0cfc78109322c0c0cf87c50ab925be0e4807d00f601e402e805900b60f9c194835106aa0e146258b0921b618840ff8b0d0f022c0c58c495f9b160f9c194895f0b9a54da4afccc506520f9c3228d8b12be0374a9b495f865227dc69a923300f601e402c89ab12de257c4c2813b03b64fba4b7c32913ee016c6c583e712de02141c58f28810b1bbc0424cc59a6a1914acf923300f601e402c89ab1b160f9c1948395084e0d44ae6942701ba173409d89f712c233140ed505d8c9234e2820c31511f60714b1e847b23f24e92813c07500e219aa80bcc5d0a6a14fc85585d8913f041444f81f49fd7435c00a4fb783ea2de41ca8c129eef0e3c5bc4c83829a320a7bac77d001501ae43f806b1a593dae284851109aa002a7b4d20d1e8d3cee24185149e3326540d64cf799ee20fa76cc1310e1d3a0e3ba800a9c23120c2574da1a89a304a6cac4c90ac615a43094d758da20cce19989468f9325c4102436586ca22aa173c1ff0ed60e5417387c9056e46f4aea457b803e1ba42bd4d63859e05f403b4d4b8be24a7205bc4fd1c2202dc27e964703e9112e3e7844b26e902de8d280b69a43093c3e29401113102de27e81f52ac61d1c3bf81c91eea55ec0ca8a891a96099c05b83a303920d0c6908b2d17c22fe45b78af1155a57fc3fd862911760f8453a8a7314ee53644f58e7b1a6a270c76e80d52292210430a8613226217649ef8483200934860e4824f0f8a59445b88be315622cc457a81fd91323d3453089c10c2a1f1444c8a6119fe299c4f588bb117e0ba4400818f185e276c0fe8531094a14520fed09f0bb202d44b240b7957a2ddc5ff8c0d17d2301c65081510b621b3453a8a7314ee3b8c4f58e7b129202f44e18edd2a3654148a485d90c2a184c84381fd090e158c05b929884cf06541338d210ce63dac1278be29a9721f443f8339066e478486084cd0bce06a479d86a09a432f943398bf089fb006427e8d4b03920f1c69089229a9700646a584fd8db61e2c1cf920909fa0014388870f043612dc259962b26b635d403b4d4b91be0064895878b08c13486690900090634a3cac24019906200641d78c6691bf1e2c20dc005083517066c78e8c88371b6c2e040198f16106c9ac878b11be1b6c418805303ea352c26a8743202200642f482270ff203dca084d4b8f1620c40298c810db63682640c5a1096e144246fc6db000a1e2c388870f0436084c64084b700ee12cc04a88df07fe02446b448df9062237a640c1c92392565246fc92303ea3edca4c8b651766431c7414831a4be20c420d86db0f1642f448188df09aa2c2e64e91e890631b6c3c5800503921706388870f159612dc259857a88371e2c2e0841b0db642143ef8acb0e1e588c3df441b8b82320420d45c18f16024c58580930f16110a09ed2ab0279110e36d90850fbe3fbc38791c9096e12cc04d8d990af507d66ca81f50f16110c89f8cc8888707d46ca878b0db620c438881f10e1e12cc25b844316f230542e08d4b17222b2c8138b5f072643bc49183c70af5352e6ca8d6303e920c62218d9503ea20c45ee8bf7000a1f7c6a5906a9ac71e2c9218443297120c66ca808f177507d66b1844318022de40fa8b911b2a3b6460a883107262eeca1a8b5e90632de460081f51722358c5ee81c91e66110c6ca8ed9182a037c6078c090d9a1d3c0ff8e89064e08c40db8db512ee096451388311cdd3b665fb81c917d630240ff8bbb066a303caa694b8866b0cd45244d639ac62eea732c9032001358e6ca877f0886400426a88f711da352cb1341f59b2a07d45698cdd07c515ae98391e083eb2eec5bc844317ee36540fa8c00866b439453341f5811e303c0618c150f8a3024366874f09c22b04582823103923b645ee8f331cca42bc65e8947213e299c395921b094a) (q (ReplayFast.packedGroup 6 0x25844fb807f0006001c0e8947c8177124c000806f18260d0ca3584930002362c1f3832906a204ec24980e70002303c05d8c010f120f9c08e81f11b160ca41a880d511f60c740c740bb892600041f3811d03e201bc0738c0f1b160ca41a88163016a035447d831d0102157410081f9017e02ec5af818f838a0e9c6ed81db05123a9c58d40bb865201bc249811d0002039c6078d8b07ce0d440f88c1301760c743ca8f3d0275058e6c583e706520d4424980e70002303c4d583bd0842376c09dcb5f01c22f7205fc24d160a00a46c387471eea1e243ca877d17d630045e68c09121240cc7228c4e817717fc5e64081892600040378c131b1634d41f38343113a51ac36b40019a6a0004126813b247602fa000c0811a6a0f9c000889d1b160d0c7e380bb05c2210a09dc001175502fe69a800124660f9c44e8541023a0af4014855d13560ca448b859312c227dc03f842b15ba071c00180071df901fe69a83e7113a04744d595cd284e074403f408180de00045db407f8c1e000a000c0e70002256c08e80290aba26ac69a83e72466227415e854100fe109cae681d1224e34d491983e7113a150408e82bd00521574498806f15fa0ca42c9888b000627da03fc06f01ce302c4d58d8b07ce22541948343076a056c32781630dae2fcc1de838511f6071421093328003362c69a83e7113a00041c586d6800334d491983e7113a150408e82bd005215744d58329122e3e044b08989010202ec126859313ee00040e38003000e07441dd83c1085604ea001c11d1a6a48cc15e83e7113a15042ae80291f02262448b896113560ca487b80bf0276020c0c78e748003000403f800315da33cc0e54081823a00a469a923307ce22742a082bd0aba245c4b08e390102256c4d5832906861a8c47d81c505c2164c21489f71f7e357c21095cd284e074405f860f140204ec03f9054810334d41f3811d01ce362c1948343010228745f88a6f247610a41a6953894df039c5eb4a1d81ce225469a83e7113a1a8c916495b92b6287469a905e943b181c50e8d3507ce256c44e8a6f0c9617dc5a94a6f969e34d491983e7113a150408e82bd005215746c58329072e38c42fe8a00943b34d4037895b17e61c045ec495b80de256c5ad838907ce0ca4037895b1b162d6c827835092b7362c69a83e7113a0b841c588438dae10a6194855d023a00a469a83e7113a48cc2a0859313ee0af47c089890d4626ac6c583510b9a28040e3860f000643da170c11d1a6a48cc15e83e7113a150401480e70aba362c72683950dae384a0e3c11d1a6a48cc15e83e7113a1504014855d1116071a0edc1c52c7a167c50e886f14de47e4421411d9b160ca41f383551a6a22742e98d8b07ce3ca41c5806f17b1039e69a855d00de047455c8493105a2f6475e898112b648ec6098cc507ce227491989ab1b160ca4040842906aa173406e80e713ee076c1de411d998a34d4249882d24661f147eb83e7113a26ac08e8e8f17ba0204214816327de0b840e8810d130910a60148d3524661f141f3889d0a823f5c2ae89ab0652245c7c0859312c225c44c489f7040a0b8405f84289d1f04740148d3524661f141f3889d0a823f5c2ae89ab1b160ca491d8ebd1f02256c4c0897105c2039c1a88395040a001c214c1d12ab5039e69a923b07ce227491989ab0652173406e89f70276063c073411d9a6a0f9c249889d246615047eb855d1356362c19483431e520d541cb802702d6245c7c0896112a2262408e85cd01ba27dc073946b03b710a421581db2a55039eae6942701ce076a662cd3507ce01bc249882d113a48cc2a08fd70aba26ac6c583290c0e2a2c3248edf17ba2a8457289171f0224c44a889890102222c7948355072e0472445cd3507ce227432492330a8215744d5832911163312249cd3507ce225408284e70926227273ad0eb2b9935665f28a8b17ad0b861f38329077a4fbc17090ea998b164c4fb4cc391ce1a2ca4e8cc492bf239c40e895e89cf139c6618cc591ce49ac2c180149987139c473918a99232f5c3e28bd298632bf455c8c30989b01bc6c58be716d639345f0489f8f12484a445c60f207607449f744e7912a041427346a78f7a0a4474783ba8b270af49c9808480df164c0378d3507ce1a9c5f58a8b17b91a9e2c98d35112a0314662459380de227a273cd35198912ee1a1918907122d120cfd5891dd1039e041813a80df362c69a83e706520d0c1da85930392067c27380e700de1c045f686d924661f0c62295d903e23fbc1aa94792bf63242037c4e7033e34d4a9484bb11ee34d427395290976164c0e486e100dd12ee44a922d189901be19483e71b16164c0e480e71a6a54a403783b524661f0c40584ba81cf139c0cf8593039222dc69a83b517a248cc3e180e72a522f5c370880b11ee1de425dce750f71039e69a83e7113a18e491987c31fc6193455081c90aba362c1948343076a2f4c3b986d90e2207c47948355070a48d447b8bd71fae12eca568917041a2544058838901cd139e0cf85930392139c3538bd30ddf1dcc69946a789ce067c2c981c91b1634d4a948bd70ef22c0c1388b4f1ab20e4c5b444e7833e164c0e48d350d4e54a46c584e711f20ca41f3888b00df1de43c0806f226e2dca353c19f11f2164c0e48d8b09ce48d41a192f10ef21e04a8544e787ce0ca41c283a90756) (ReplayFast.packedGroup 6 0x2c640508b3d11da08940618b10844b07bc0e48b2500f201ec02d807d00b2017481b8b210b62028459e80df166a1d5412683270a6625e44fb800f0d9a1882050c493162210ac2a0897b01420b8c59a807900f6016c03e805900ba07bc81b855d1682093c5968c67044915762498b1124aa2c62050c07900f6016c03e805900ba07bc81b82e3166a1d5405280a1070a57ca2a0c2e3166a01e403d805b00fa016402e81ef206e1d5405280a70a81124e1718b3500f201ec02d807d00b201740f790370eaa029405384930a8328f441e87fb16822aac58c449385c62cd403c807b00b601f402c805d03de40dc3aa897b0a650b8e58c82e3092514ce03c807b00b601f402c805d03de40dc05280a1070e57ca249c08f00f201ec02d807d00b201740f7903704622c44193838711ee02940508b1d0eb6097c4bb8cbd188e0dfc07b8ffb015a179c44484c30f0a369c31042e396320b8c58e91a50a810b8e1cf82e28887029405095f28853136c63842218bee2c820f7c1ef04422c64ab18b392bfa2ce41e086e10bba13545858d9e844b150458e422188862cf4052807d00f601e402e8059014e016c1128b35044218843e28761107e2c441128b3500b6017403c807b00fa016411086210ec228f44bd83871ead08861128b35162207bc370842904422ce41ca876b15ce157452b82271dba124c39f4221844a2cd41108443167a07bc37080a5014e14cc38887f90f8604c4592883b147634d47d98b191a662ca22aec0a501420e546fd4533844207bc3708711026238943e0442983de1b8412687f508521ec439f4429844207bc37089f4844b08940f786e1049a33ac3fa87b084b72c945458b2084af0e54815422590162c442218b3d03de1b8403e807b00f2017402c805b0dae188412d82250a6610a412b453392f2157458a8c6507f22c6212dc05b00ba01e403d807d00b207bc36b862108862cf44e38ceb194a125c1138f9704ae2c540018978844b016c02e807900f601f402c81ef0dae18844058b1108862cf43708225044e095c4bc855d162a0f7465287b908de051c712425783fe0294050825704b60e541c9876716322ce4584954d163908960f78cea84432c44370824d00fa01ec03c805d00b2016c0f88acb0d7a188411082252c26078c0ef82d10a66291c59a453388862cf40f786e1014a029c3e287610a662ce439f8a5f0ff2208441c8015147601bc58c91f316291af635e8b188daf1f5c6fb46bd849a2b2c58881ef0d7a1b5c4b18b348daf2c441268acb0d7a07c42218b3d03de1b8405280a70a662ce48178c45205a078c3e1873f14be1fe44108015107628ec69a806f11362c541f091f28d7b07c43868df7166a14cc59c86e1049a1af408287bf09fa51e235ec6e10f721efc40f91c88a670e543b5853315cd110e0f786bd165a332458c88ed08862ce2299cced1e15110e71d95fc879342141e487df0e1e3fbc221947887930f2429946bd83de1af459c8b1918ee0f941d58b21165217c458446bd871e1af459a876103de1b8405280a1110a295c76e8d4f22f62c4c12f46bd83de093418f88f1163110a61138cea863f1b8440587d90f721edc434886718fa0bac2a1831f06c3343c54b41ef83de0d8459c41ef871e07ba1b0c36103de10a435e8b11049a0e345848b192606310479546bd870e07ba1b0c05b00ba01e403d807d00b210a43108747014a2cf41b08b292bfa2ce43bc877f166a2c743e28e49147634d49148b2086c307bc1b0838f16710d860f7838519d222320f7c1ef16721dfc58e83610a8210ae8d28b1886c309340f78b390efe2c743bc8b3500b6017403c807b00fa016421486210e8e1b84a98897b147a0d8459e854108560294053917b107e1fe43e187b92bea183e1628f3e8a832ca42f68b2089271fe48bd442b91d603c21b0c0a5014e334a0f7c36114ae353c0f7436180b6017403c807b00fa0164214902b0c4107be2148747049a0294050953104be3c2c11381f103de220c1b0836b16320e742ee436190fe47841a6c6e1069907be05280a10e8e097c1138429049a54c437081ef10fe47841a6c4db0e8a178c9d085e683df1d1c78581f1014a028412f822708520934a98842b06c21b845038c7b1a5a0d3465d81ef163a2c849a485ef193a2ca2215c7471e1607c405280a104be089c214824d2a621b841b38a0711061b8459085dd0be617bc08b8b1d1652414464e95711a5910a63b98b390eea0f0658e834d8be62c82170d16525ed07d68bb830883b32d7c04091c71825074636d8afa8397000c1ca89e8838f1b8483d418f837a1af4b0d943682c70e74b1e413b97ba020460992670bde17cc2fb8bf7179a41f45af40bf8a4e02fcadb801482530a841ee411d97ba02046d040bf8dce1ba4079887d0f6a148499f83dc8177031c3884081810207640fa4081817607d43c6808081772f745e6936d03ea02ec3c080bf16062eea05dc0bb181e04744468bdd179a07d41d6936c823b30045e68c090e9a07245ee80bf11d604a205fcbf703ea2f740ec9140817707d43c980819226223a03fc4512af1000e03784930002304c0018d8b07ce0ca47db8351023a2de48318e4d0052039c2ae8d352466419444e40038926000400180bb1775000e040824d0926000408e80290aba26ac69a83e706522fdc6799233113a0af42a089170b26))))) (q (q (q (ReplayFast.packedGroup 6 0x2be43a48eb514910896221822515a21c6c01d803d15ba23dc47c8af915da1fec3aa872d191a29dc45d867304b5110e58288e115b90f0662393152bd50ef62f68ae4863f23e456e425b83922ba2112c78d15ca2b7469983a915da319c2f68ae08443016431f8fb3113a184c30a82bf0a6a058470941ed8eea1b6426a8d9f0e86141c70281df0aea34b470741cf89063f6a0dac0590cf619f44428a511a6a3a3454582bf0c8a16c44e18d0b185e276c0da806102d205842ec8f3b0c3106d602c895d0b62270c6859016834f10e4472953c817f2e5c5d28a8b1731029615482a1029204fc28f807681431f6406f88f119962e3405f81a7014a028445641a78fb223c4456880b0fb21b843db88f1193e343a05fc7d911e2332c06f8bfd1156337c6648d0f0f12151c44840a581be1f644788bc9115a037c4788bd90952301436687d919962e3441683fb17463614194807d0b6202fc052831d128e2dd450c8e9a817f037c6878bd90b4a52d2052c05901be0fec5d1882d1a1e361403e88f117b216c43ec8ccb171a0ca429683e1180a1d3425486cd15722bf4052945d18261fe47fe894710f2289c50c89af19e21c9c39486fb098a073c10090051baa44441de40a19a1e23c43ec80df0b4602fc5fe80a116ea1e548f140bf8db64b82052c40d1a1e0fec47887d9101a569c0f640a183fe028406f8bd9105a361403e85b107f62e8c19483e1128e264c1c3834e81471e5490940a191e2037c71586cd180a1dec3ec9213063d01f65f280df17cd01ee4ef851480f31c542478cae80bb29245e1405b8f021b8440e957f0e7e08f4370881d1a5a3c240d340599632028c59c80a1161a0ea402c8f231681016605f8b3d01422c340518b39075201641388b3480b3028c59c807900f6016c03e805900ba029481b80a112de2c3205fc0a1161a028c59c80a787523432052c0a1161a028c59c860901422c340518b3907522c62051c05b00ba01e403d807d00b2088431080a30ec62c743a58b31014a2ca426a874701422c3439c8a5c814b016c02e807900f601f402c82210c42028c3ae8b350e962cc43b18b1d01422c342d38b1911f6023478e81bd19b5028e0528b350886016c02e807900f601f402c82210c4222145278c470146089c053903719f61fe458c80bf162a49847de8b410842566a05fcb1900b6017403c807b00fa016411086210886028c11380a7206e33ec3fc8e7d014a2cd44428a4f188e028458680bf0842541c1bd8f53064e0fe4588960102e24bb205fcb19014a2cd40da80bf167906d61fd8a96817f016c02e807900f601f402c82210c42110c0518227014e40dc67d87f91d26092c04b8b191cfa029459a888514a234d40da83e1267e1f6c3de80bf04b506d602d805d00f201ec03e80590442188422180a3044e029c81b8cfb0ff21b3473e888514a234d46c383d71b760c943e189f70b962c82053c0a5166a110c4428a4f188e2c6405182270886029c58a92611f7a2d0421088e51a79029e0508b0d0efa0c747a489c710161b84051823d047e188c99f80771d664e3c7cb8091086a06d49558f18814b110c02d805d00f201ec03e8059044218844428a571dba0294053883f0f8a2cf458c83e52bf90886051844300fa01ec03c805d00b2016c2a08b350442089481b87510db6308452b8edd22f61fe473e87b8844b0f04590822501422c34051823d0f2508862a08b350eb61da458e80a301422c343538b31047a088458487939a5a1cd626a87348eb71f0c2a08b35088602940538cf711091a9e3e18541166a110c05280a70ea233dc61045418a822c82342c8450d911506afe80a1161a1e2405185f30bee2c74584899d09aa2c640f7c31d011a0bec07f40a38782028458680a319ae2cc2051cb190886029405180a703de2c542a08b350ea2308452b8a591dba284441e87f90ff62d04acf8437119a234c46d88e70cde2cf4594863f0d6115060508b0d0a82180618e879283df02845868601167a1a1459a879503de1a9c47d95fc83df02845868601167a1a1459a87950886220c44287b50e962ca4596808d220656ac0f78b088d4f0284586831d00fa01ec03c805d00b2016c5288a4f1b0e000c67f8b1107363414144862103e21d2c65b87c324261fe44068c3b16811a1622180a1161a029405387511842294452b80031dba2c4441f87c30f8a2cb43c786848c031d6c30083e11a1e103c353475b91e2236c59a875b16811a9e0508b0d193e1a9c59a8795063a36bcafc46a7865e110c05280a70ea230845288a5713563b7441f917b0f861fe43fd86a7168118060508b0d014a029c41c8b4111b622b43e1884314ae3b743008b350ea220fa300c8db0f2a0c743008c93243211e2421c4431842221459a874b0fd22cb241cc44301422c342138d7d166a0c744788601164211f42fb83a716111fd63c7821906ce21f46f991e08f6b0284586831d0bf217f458e8b090f270e9c8f6475b8886029405387fb0ea233e461046bd812201da2aec3a7116115061108b088a6718e42aa8ecb1d31124e3c48db088872c641e080a1161a0e2c1c88b1101522c22215ca4d23a90b8e337907c844b17dc58441ef84422ce2050c0a1167201e403d805b00fa016402e81ef206e1d6491b80a116720e3c52b8d4f00f201ec02d807d00b201740f7903701422ce43ac84428143) (ReplayFast.packedGroup 6 0x3a0c76c422581520e745b485ef16da07141128b77098a47545b9869116f20bd46b0868116e21b0412785a116de4d6cab742f581522da42f78b6d038a13143488b7923aa08941ce82f50d8216842cd935b0d4e55bc5b746a796e62ddc1278b71193a30e46bb9397277d10ae02c8b7716e62a3453a8a7313d634d44e1889d1132210430a8613057e0584a9093df12623fd409b894f1f92122c0728a7a85eb02a45b58b690bde2db40e284c50d222de41128b770cde10ac0548b690bde2db41128b77038a13148ea8b730d222de45b592df09c619bc3468689002a0bd41ce847305e20bac00a82f5277e1a9c3e18e8d1d4a29843fd8cff16e23ba43708edb29111a9e6dd87bd16c6144c4b48ee885eb108417e82f5117e29cc69a89c31132184c3e185130f7915060e2839d0d8615044e786890b4200549ad957c8d23239c44344c581522da42f78b6d044a07141ce8381098a2de40828cd111ce409c2d0935b2c511316054839d16d217bc5b6838116e608945bb84c51ac2195ca598b7126b6093c5b7821b06cd13160548b690bde2db41128b77073a0e0431c8b6b204e1a442628a61113254845b786db06ce0da4ad982130aa2151c69695c501d513160548b690bde2db41128b77073a0e045b98b6b0d22409c96f81c5098a33fc35394890eb61ed643d83670e06386410f475b81520e741c081c50eb622f4210847306420bc41758f5c8eb702a41ce838116e608943fc87fb16e2447c64e8d7729ca4d2cad946a799fe0cbc61d89470ff21fec3658b7109aa30e43a2886106ce0da40ef80c88d2318e41f0935b07ea47e4545854716c6298419784271c5226a434844c596ee2da433786810d6a2dac813962908570f841fa8a8b2a8e2d8a1c0c5a727f6410418fc6890d1a0052112c1c501520e74479842b1485058e0b185a727f60c5499841eb838a4752036cc352a2d00f655d8014807747840f5403780da2bf4572803b15ca01b457e8225007a2bd401b83bd15a100de0368afd006e1dac57c876f15c200f40e38af4807717dc5664039ac3a1d0a01bc06d15fa0e3c0368afd110a00dc01d8a571a9e097c1808a4f188e0c7c5828ae500da2bf401e8af500724a9459b838115b22b542108add07ea17bc2ee8aed073a2ada18fcae500da2bf4112806d15fa0c7c568838f007a2bd42628aed0d164cbc4098af90ed622140368afd071e00ec01c8a4f188e0e0456e842121751316036875a88c313543c18c2318710ef63c184d50e710c7e01e8af527ae2b940368afd044b17cc570406d807a2bd418f900115c2089401e8af5063e4004570806d15e200ec01b80391bbe2b541938dff15a20e1c3b381ff015d0c7e262882d007a2bd456e844315c20c7c1de8aec88871dfc1e0d12b08c108963538ae480db01b401e8af50ee622242218add11f20eac4928aed159a17ec570406d807a436c57a403d80da0894637806d044a1c6c01d803d07821b2c3668af1018e1ed439687f910722c143fd8d9715f120e646688cb259e3c221e0c839078257aa41cc06d044a2b5465f8ad52bd628b4568822500da377c56689a712fe00ec01b8039071a20e23daca2d134e25fc0368225007600dc01c83c115aa395456887b5107309740f8837f065e248c5318adc8f6b08946ee806c87830f0451646a78bea2b321e0c9a700da089444683851e0901b657e822500da2c141e08add079b203435343c180da2c1457c8751079a0f04566839111090f060368b0515f21d441e683c115a20e3c20b43cd844a00ec01c803d14ae293c6468c470e561cb443a87f9119a10841c143c180da2c1457c83c115c21d44112803b007a01441e68a57191a369c395872d15e21b2c3fc926b0f1e232c4668d132c2a247c78443cd910a0e2c56e80a915a90f0657c8751079a308401d803907810f361c28af90ea201b45828225007600f41c58ad515ba096c56c832f079a1cb43fc86a7a4d6486446643cd80da2c14112803b007228b44d38383084217e47f48aec84b70fd419b83cd238a3c22036c06d15f21ed41c5838f07222b5456e8ad1159a02a441c406d84b61a9c112871b007600e4421888b0e8e1d5c3ac874b15c22b4457880511122250c1c08e8114ea1f5c0368866928710846ed8adc91230e141c58d4715a9222e112803b0072222c4d28a57254a2b64442838507160e3c56a8add15a20fd468e488b844a00ec01b803d1a9e32346d3872d15e21fe43eb886d10ce0c043c48ad1071e097a421c5a710732b842f98ae48a831a34a5b425b959a17dc5724225807600e41128afd11162b5456e884312862bc42a088e7160a224441c8a2d134e0e3c5688a5304b5250e1128afd0d4e210c56e88f311ce2c041278b049087210c56e491384320e6c18e878924120a3c14488b127ea1fd4a838055023e250a458c39b0f12086418e828f24124d6c20487eb19621c6436e93db096e03ac02a43c194ae293c64683c091172b744458b0511ce1502445c22515fa0e2c4454891807600f444846a78d4e2bb2448c7512b01222e56e883910872be447d85418a822bb241cc22515fa1ed601d803d0ea21fec88c8c208eb72bf4353c5ef15c9150657282250bde2bf2112c225098b2be4221c8f715b9096e9528ad8844b096c582822515e2093c58088ed15b9096e1128af1007600f408288d5018a23745748b0115da)) (q (ReplayFast.packedGroup 6 0x4da403b80ef03064e6c3cd91cd1cbe055c2c1413b8276067c21088bf2285067e23b886308e504ee441913b11fa0c1445f40f5910616ec208856d26b6002c09d80f5033e178a09dc105082215b49ad800b112216ec0b1839d10b6005415183252182179c337819f01ee0c54239842106fa3a0453a88bf02750a8e1ce84110ada4d6c00588910546160c42d8015105e067c18a847305fa581c4a1d36500ed216e2dd86930bc50a8e13684110ada4d6c0058891073a007c90484bf0a0e1ba442d82a29123040c68f485b8b3a15d44fe42a38b5a005472c831510b611f2005c10502c602a41ce81091106130c26a84cd001647842c192090a3a320c151456d882209b4441810502c602a41ce810900ea15b447e819f2c520fd441784c309aa133428e8583001648222c1c0eb1e8e049a2b6c0750b760e7444180f50b4615b41fa83371906160c1518f670a0e1544ad2456d815216ec44180f50ada1c2e9ca84d51502179c3728f468adb168c44180f5020a058c054839d021215b4093870b0a0e130c2668f690a391c2e08184b10aa63bca2b6c5a3110603d42dd8105021215b428e84c30a1e04542f3456d80ea01cc3f695ef096e25fc38c451d80b200dc908888514a2295c5278c8d19fe311c721851d065e30ec77484270a1a42e42b680071e8514765cf8b9d1ae22d8a286c059006e26ac1978c3b1dd2109c81291d1217215b47a1808901722624158441184da220c1ce81bf0372104428684cd23c2147408f80eb0e16168c7b585531cb11c2e9ad8077041e0d9a28ec4cd23c20e74a4b81b909a2005418a84cd23c2135444180f50a3a06fc2dd816301520e742d1870b0cde179408c8f6b0a8a1544a14470b86d2041423488711f161fb43fc9211206204ea286c0f50a3a16ec28685a30a1e1a9e08c85e68a1b06fc2dd839d26b619b403b86a706de083c2f3811924fa3d1c7c2850c8d4f16ec30fc1130bcd165e86085e902260da228ec1b905461a9c7b3882e85470cdc1fa84cd09a200542198cc11f1e0a8c0794411833e20bc1ce826d020a10440cf85bb09aa13342cb920d1149067e7b3866f020a09b444188fd02c60e7428e819f07ea0cdc8e2419f9106041489d85bb0bce46e407b819e8a3b09b444188fd2276058c1ce84d5099a478428e956114ea35cc0c488848a3b0fd48e24411820a220c2dd839d023e044c828800b082231e426680eb2412165a208c5bb20a2002c2f49275099a3dac075920924e109b60b180a9073a220c205826d020a16ec6c28411037e06e430f811f02264144005870b218237ac2f48367002a130c671851d20da117423893e324223e3c4b7470b98f2133470c80ea8c3f16ec205836f12fa147470c91e127c64c1462a441181520e74208897d2182187c32f891e882302a4077861f123e102c1ce90c106ce02a4077851d27c636142088c6b1146083c62a80ea8c3f102c1ce8f67123e31042c18c6b0c3e0c3ca40847284db102c05488910152250c4ad8969081602a41ce888312fa0d9c08f8113133a026c2688deb1d3a3eb42b985810a121c2c3cd826d0e8926764b4839d12fa044c2058367037206fc054894302c61a8400a85e92642130c26a84cd08ba11c483680eb04260784908920f12df0bfc44287f9190925a64b4839d01521044451891e92d302a44a1840b073a220c459895b12fa0d9c077866700ea15342a8854712d225bcaca897f83ca03ac36e821e92df02a41ce826d03da4f8c3df49698136134474e85070a1204546f5858112d2087c3cd81e50e8925a610987051a5a3cb4075495b90fa21fc19b833923c2430426695b08823102cb1484e30821250e205839d11b6224499088ad037e138a1acc8e5020a0e741fa83371a5210dc1ac8cb30372054c276892581d60da2175c2eb25ad0d661fa8358923f102c99b8e1b260522464788a5b11174c0c99041d591e60752444cbeb182a221e5ee8c0f1802210e3228c2c90730eec1e1816121fd1d6e21088b920d211ca353c3f508660a9c7c7458388663e3c175847283ab102c054839d038a075228ecd451c05058e1c781628857168432b86c086bb0d9c107903927310bd60e2839d06ce0da410d821301d656cc69686dd096213342d0849d0a8e1b02112c6dd099a37a20fec059006e19142d887c503f907567d1858282c702a4112910723c20cdc43f80a9073a07145b4816307c24d6c204840b06ba2ddc093927d1b462de40ea8b6b0cae14720eac33716c62a2c5308cff08563ba20b1c0a903aa07141ce816307020bd44798583915a138e23e82cd2c510e060e2838123a90bd60548b6b038a0e740848b6905ea2de450988e7098b409cb1442f5866e2d8c1a184e108562ddc2d8864505e910ae33790c085eb10ac7744163a3c202a44418e7302c62ddc5b982f5098a2dba17ac4b305e913160828b79049e35845b841d5838a02a419b8b6323c20e7444185850b42166c2d3935b16e613145b7930303aa01dc2718b790b0639cca908eab1d61160e2d080a9098a4c0c03b935b0b3607141ce850508fa11dc18782cd002a22b40d59027296d141635b90c089c7239c2c1847d212a11da262c39d038a138c44185a10b4e38ec8f084b305ea02a45bb8b7326b6161466184c516f1138e8f084b310fa1c5c387835f0a0a04b2262c7c3164615ac5b884e30ea21fec98042f590fa) (ReplayFast.packedGroup 6 0x1a2499a8015111205542f380bf10fa01b205fce0f0e8e22145288a4f1a6a33fc6238ded017d00f600d800b1ac2075426a8c9d073a0e040b180a9007a19bc3449335002a22240aa85e701ee044c43e83250ad61d1c4429031149e1fe46238d3b0e89044e00584d50bce0e7408941558cde21ec69684811ec61d1ca84411386d230d4440403d89aa32741ce80a92182178c6bb932f03120d74696400b8036071401e86810b7610ac9ad800b0bc500f61ce801b070207540e281630152220c01e83f5066e07844738113204e1ad40c487b524221e6c44494e5110a293c67f95b5064211cc2108435117a00543fc834108321eda089c01b03aa0e741c0803d07ea07844738337038a058c05481550b42067c55786c1110a19bc3448a51149e005467f8433022611cc5f58c151e66522c175936682ab006c0ea839d070200f41fa81e111ce0cdc1da81c502c602a49059211111255ec4428a5114ae293c69a8edd191a33fc08991b30b0a05540d388bd194206d46be8d2117f106d601b9211156a2dcc5f28c0317f608bc0da41a7a4221d6c45c921517f5055619b83f5073a22fc210894329860f5a089c66f0d1a1a2445f8015054e315a01ec01b03aa058c054810902aa4d6c01e8113110a293c62381a7031207844738889218a14747e7902483c307540e280a9073a13142a041a78d661adc2a04189a1820bd2089d35b038a02a41ce8747242248242c184b30dba2324b148505128500f600d81c501520e7408987472422109401e411382c6006c0ea81c519a2044c0aa935b01520e7444281a7031219bc8d990c1204e250a0d3c88514a234d40898d391ab202fca4580f507a1055600d81d5038a058c054839d0b42334408981550d8219bc0cf8885149e062467f8d392ac2522a0cfd211096e00f20c4ca51149e270c67f956116f22fac5d38c091e66522c30a832f076e531a0aac163003607540e285a119a2044c03a888301520e7408486390aa200f469c83e12c524c8c86082f50f3656a428e4113981a2e946038c1501eb109c6be403d8e8e48449048507099a160a00dc16304da03d400d83e10226006c9ad80a902c609b407a83f5007a12dc3a3896304da02a40b180f500364d6c1fa803d096e07b40c441158eb2300a01ec3e1007a04549e085ef268104561f08113951234e4a28403d838e2a24908888514a234d444e80bf17d22f6c6038bff065e16c47f2401b873a00f400d84cd2ac9006e1ce803d06de006c08985e7022a559425885090a8609d201ec01b022601d4054839d007a087c25b8225028b4784492413b8372040c093411f88660f6a01ec01b073a386200dc11300e603d4136816301520e74084887b10fe34b42de836706d2084c0f0811f003606e42cb84ed0986135426883dd002a3bd428e401b83be078403a8073027600f421d810323e6006c0d6403d9106051401e879b02aa4864151847282ab13446f5811524c900f647292b50079051626a874526ee17a209dc1df03c201cc441813b09da0f740aa84d5275a23f40a241559106042428e84c30bd20454932879b033e1f6ca4d413b8212040c8f985e90986135428e411f9a5a078443d8883023e055409d81ab08ee11cc47e885d10a21ee20aac69d1e121a7c0d393cf0289047e2ed85bd10f6220c0dc811f24ca04ec34e8f09034e10e43cd9347268904ee35085790b021f02089c39d022621fc6968367041e56ca089c0f5027605540898305058606e435086a71f590b0e08985e7060a044c07a813b02aa09b433280a9073a040c3508fad0ae60454283836f058601dc2088183241212cc06542c3873a0dbc07a807105920b0c7c8847312b60f74a4943058bc6044e07a813b02aa09b40b180a9073a220c26184d5099a1344182845d037e01dc2f281131e8e083c1b7445d91060e740848583241214742f28103002a10cc23b8473062a23f2182c39d0d4217840dc81ab024e11dc23980ef1fee23f20aac39d060a1a74784869f087211740df8077061e11d447285ad09fe13342f091e1299e05542b6811f01d6144490484be8adb47841b7820f01a513fe2f3811918f1117678484390d3a02a41ce847708e6239418785ad00ee03bc093836f0bc2141c2088425a41212cc2c14411967e087a182c0a9073a178c93788610bca13447a3801524122aec21c84bf0b5a144408c8473061e0a8e49f88d2827702a41ce8883027606fc0dc807705460c142f1842509a200f2182c1bf00ee02a41ce88830d3a3c24187843908ea239446285ad060a135426684f70f3647842084305873a0c142f382d1041e04647a38c290a110a8e0dc874701ea09b40b180a9073a220c4428a4f19fe0a8c89d88fd084a19bc35088bf09a2108418282c908e91096860859709aa13dc3cd84118e0a1092151c1b901ea058c054839d02121dec3c3831b054611d420886a1002a165c21984c30a3910462688597060a0b4425e42a38636058c07a81b901520e74084885508ba212415185970d4215e418282c30f790c1630f836e85ff3e442f342a390921e1c3bd84c309a2147400a90a10532091c17f413b84da0e74441813b099a134427f8583025604b408180ef002a01dc187820f08e611f4a75843910aa23f209dc74701ea09b40b180a9110a293c67f85e30cca0e74441866f02763c2434f843908ee11cc0cf88c5061e))) (q (q (ReplayFast.packedGroup 6 0x2dac28b8b83189a0ca44d0884d17ca28bc5a88393036e248c16b8bdf01020eb45b58a8520fd21360db892301020eb4416825289332eb416b83e517bd06de5d681b707c20eb45b5851717c2291c5c181ff09322fa44268be528361f141c39166909b06dc99f82d717be23e41f08a47170612645f48081075a2dac28b8be1105a2164438845f109a543c3bc8be3111707fc1938387069e2afc6c587d11219213647c884d112521c63ed85a5148623e41d68b6b0a2e2f845c181ff286e2964438961b0f2206f423d83ab1aa1216699f87db086a10cc226961b14b506de5238b8305ae2f7c1d68b6b0a2e2f845268a5d0f8606dc2108dd7111506de5d68a4d05ae2f7c47a8a5d08de070c8df83ad243a11e41808859036e297e6758be294bb2eb452f8a5d08660a9c6dd4a5f975a0b5c5ef8a4d11ea586c4058435037a2f8c23c8301036d29765268bad05ae2f7c47a8a5b0602222c0dbca4717060eb45b58387064e0b5c5ef8a4d1486145c5f081ff0d9a08c412c8979036e2f3a52dd4370b3e16946db801494b31de4aba4a4d85ae2f7c24c8be90a2e2f845f28bad11f202041278be3149a108452c90012c91296647c81c524d1293624c8be9148e2e0c1d68b6b0a2e2f840ff808117ca1f14a0d838722ce0fb4193824f17c61b8416b8aa50bbe2efc20f8de31b0e34d480390b512ca2262523c2d717be46945d64a43875a2dac28b8be10e9e222e5428be289330b5c0228bde85af01f45e740d7872621d436880d682f720041ae407d82f6126435183ad16d6145c03e838d175a2d44476840b111501f6040849902f6024c4918427065e220c03e83ad05ae1b842f685df177d05ee1d6808109321a8c06f833b175a220c476817a89332eb40408be90a2e2f845218be5049e17b424c4a43811e415a516c74f036e243224ccbbf08862f8a1d6cbcf075a2f7c5168b512b7a415a1d6ca2d16a235245168b5109322f940628081075a145c5f08be9049e18245f14a35a5ea22f2516c5f50be22efc5ef95a11759145e5d68dd9145a2eb447c8bdf11ee238427e851689af125c26b407f873e319c3c68d1b00aa01fa518c26d0b85006613d80df003128b65d690bd1ff6592216bc32f084e0b5a28bcbbf0bda2f3a26bc4d72b2905ee5f38731184a155428b8433086a005421087c301262e0c1fd80df001e24ec3f38be10a6e05d40bd8b6b2c52402c6eb83ab04862f8cb2486e1103e38ca50ec3371a01250e46d88af115a1f0c1f28cdf12762ff40bd8943171a287460b8bd917e63abc0828be70b6211dc60286cd1b6a17c45ba83a716b5287646d857d9da23f0421b898f0af215f44e54943820a2f9c46d8bd90b6222bc49d817502fe337c5fe83e5115a1f0c6058d291286062c60249438d9a1d244a18a19196e07c41b7839d12091cde1c68c7e848b3c1c3de87370489285e68796369427343ca0b43a987523792505c4271245280604c809709be007c12549fd83564a4a350d1bb0d4127d6370881f0f8126ee3fc8cac8b5353ac57f40cfa9be033ca1085a8935f3d1c092499d8db658620d4c1a9144925fe36e86df01d525be0fd83ed233d25a61ff8cc092cb05b4262495ba4223a8a4a1c189128d190630d86170c3e190413a493f9f7e455c5ba493d842636fa243c9c31a6a2a2444c889d0c2a184c3e687cb02c2121c2b1806500f5003e811878d001d24e67c48bd489c723e41d581c52c16138a418c831124524ce0fe8bf8912327ec5338a750c2a184c774889092630f441174925860a08ba06bc1ff1b0e34d46c590b506a609d406b841092332dc41278b6e922f0c0499f847480b30164618459380b2164a48ac0591c250b9e02c8ff0806f016401b82e6922301646dc4023806e016401147ff806e01643ff44a380b200dc251490d806e42c2485c059006e317a484c0591ea1232e02c9002805b016401b802c919300dc02c8c8e918b00dc02c9196912301649ef488980b2285a431c0592a95217602c8ebc90b7016462d47d580b21f5242ac0592ba9214601b8fb090930164547482f806e508a3fac059006e282a3dac059006e28d23cdc059006e4fda3adc03700b24012382c03723791ad601b80592105027e02c8037013d1ace02c80371b211a9e02c932c8c870164995461f806e40ea2edc05923fd170e01b909c8b2f0164851457b806e01643214573806e01646c0456d80b23ab22a0c0372191147601b90548a0f00dc4b24505806e429a27fc059006e28c2262c059140106c601b81b0897f00dc7cc44b1806e01647a1445d806e2452006c037001910ae01b890c884b00dc02c9028882300dc48843d1806e242a1aec03700b230ba1a0c03700b224f2182c059006e24e217ac03700b22462164c03700b224ca044c03700b20222161c059122d0a8e02c8f8080cb0164032427580b224c2136c05918b908be02c8e38844b00dc48441e1806e01644dd41d580b230ca0dac3f523e5069e8f5903516dd067e84b85470af506261978ba282c71e54283415598262e8c6028bfd0d9a3fd2089c7830dc2170a05fca0724a501b65cb827f1dd1006e1cd87f48017006c0058c9d007a1a2c4738d7726ee232a01ec01b0016358426a8c9d073a0e040ea8163015200f41f0935b07ea16840368d7715d603dc31c855103da141c4448747110a34e45278ba5188e4092036cd6109aa) (ReplayFast.packedGroup 6 0x16a176c05d05da23841d442ed8316017203ec48313b101be5da8bb1066a2eca02ec02f00de0174176807d0263072436c813085db0174037802f112a0bb43b984af1502314a176c02f0c96020425f8a731a6a226433985b11386184c29a889d057e18540b0805d0dd6173c015848300ca273417645cf895e12fc53a8e7b13d629cc01780810ce616c4303805d00de225432585d90bda314c013923f178a2f1c5b38fa10ff6121c87e44af80ba01bc0178785095d12fe01780810ce601bc25f88bb0bda314c5d48bc51ff61fec47b8bc6897f00bc037805d0ee612be2f68c531fda2ea2176c5ed095d079e56583da80bb01bc25f85cf05ae017401780810ce616c432581e714ea29cc69a89c31132227430986150a6a058415f94690bda2a745e282a30d9a26dc4a48ff5064e0fc20f3c081005e19cc45d81e729921feca6b41e7805e23dc7fd8c5280bb00bc04085cf05ae19cc2d884bf00de192c02e860903ce29844e086130a2623dc3bc86e104e2202c4e38ceb0f6e1f6c8068e0b048632b474541e791ee1de444c87c304e2202c675886705da442c12181e70f791826040867329ae17b454e8bc303fa314c5b383ab0c11017604086730b62192c66e875f117e1084a6b805d14c2270430a812f187a282a3afca731a6a535c02ec5ed00b9173e25f85cf0e03072447484510391173e25f81c9078e248c2e7806f010238d4017870114ce3f546258fed2099173e0379413005d12fe03783a9975217b4017426792ba0d72047cbb321aa2ec2037c02f00de099c1d48791039212fc523808e897f00bc0378267097e023e017806f04ce0ea404790be897f0ea43c8882d0102072416b954d24862ecc5d886cd0b622df42218a8b240a299a221c6cd07da2d94193838703fe27dc48643a98102072416b8673112a192c27e80b71c6e0c9c1d481091d9e24641c38443049e1fec1188ea5155a18a445d8e850f9a1f2c1f78a79085a10bc17384bf2289110e5588932875322546a541958dc246a439e8743067a079c3fc881f238256448f940bb83ce56ba037c02f010201bc1e382d70b62065405d8267075229d42f8844304e22ecc5d886cd2409110eade8e508753099c017808100de0f1c16b86730f2e0ea46bf9542875309c48fe90be84cf22540e3844280df06540178081112a248c0378a7304ce19cc03e8e270391099e040826704e23bfa133c081088655820cad5bd005e35bc86740bb8b9e02ec13890bf005d02ee44a8a4d120642f2017c02f032a02ec5268bae8177065405d83a9175d02ee05d802f032a099c391c10511bd099e01781950f16016a05dc02f032a1e2c133805b005e06543c580c70db602ec0e8870f042658ac81e4267832a00bc92f8723112a02dc72a8267120506563d8802f0ebe1dfc391889524ba06523d8c02f0ebe1dfc0e482d70b622fb45f786cd0e461e5c5b6874717e21f146da8b848ebf1c8c5f88bed0f8a00bc44a875f03922fbc0ca82d70d9a1d242d88baf196a23845c28db51f3a2db202dc05b0f611d7e391802f112a4f4c2214723805e023c5d7402f975e00bc47b839f9ff643a2017cbaf17e20e7c16b802f17ee434c874439fa1d20f1c4918105039227246154131878e04c46814251a48643a2017cbaf21d21c8c1288a6717820e7c7f6878d005e2db21cfc72304a2299c4f58ee3073e22dc32285b1105a2f0444a819517da30dc3af87c50bb21bfc06a92011b1a07c402b836f08d204b2391c8b70c8a20b45e08895170a43a4446819517da1c8c6aa8b6c911b43a445b8607105a3fb43c6877304aa107c49186db018e0efc26b8c6c84a3191444c87c517da099c32288990f8a2fb436d87c32a462db41cf88b71782223c839802f14ea22f421382511245099e1338bf721d2238485e4267916e293487441b7817a06dc1f2928701be03320dbc0bd11d64b444468797036e377c1d580df018a346404041b7817a05461f288eb111a4b443cb8dfd075d02f649880bd26122fd45ed80bd126217c45ae954d177102f64988bdb14b22ffc4f68c15181a2a3c5fa8443180e07240a88267156e1d240db8a8914ea2ddc05b94b11dc602f487d44438886399255bc9311ade2e3c19389ed151e2fd45ed8a5917fe301c0e481510d9a06dc53a85b112912a3e4988a8f2b422ee2547cbdb13da24c452e81b70b62303452c8bff16ee02dc9bc8b8f064e2a3c6038ca115671b346934a8f9262400447c8bb8829305241ec49319772445c5e58a2f126108b6401822d1d092a0e2b08a82951b1c1437d4a83860a2aca4f2c59100ca279204ac0952b5d29be4058c9694b329bc3c28a5915062ee252ccb5d14de1e146668bf514b241d2540c88f19c20eac4814a6f94b22f2c5ed943117b629645e580cd220929766b081c894b327b45dc8a4d811e376427e4a47a4be106a521d567042602ea3d8c1050dc2207439f873d09a6133cad782f385e61ec24f6caab177124c65fa85ed17b516f636e85bd1db5224e36e84910e1d21c6138825490b33d8444e484d93060d7205dc6db0175145e06e80e3126106861ca81a089331e542d18510875b1fe46d4416f824a05bc0694393849639f440887b883431d940ff89ec833306640d0812a84b70e7c470825a85af2eb455581b785ae2f7c5d691a5036d07a640181e8836f12645f482d717be2eb40db8923075a)) (q (ReplayFast.packedGroup 6 0x15e43de83c511590c4e4fd8a67062512be25786470c8a2a8413644af954a2f3c328826c88a334b41df4443979e194c3288d35154a27dc2c9889a821b043413a442985ae2f9c2fb8bce875f17cc5e74025804a00a413043a9838a1a421d1ca5101ce027c5c1433984324c6438a91e109660154821845113fd0c8e4bf93da801f23540074303864e416217cc08913210bb699d8e1b042e421214bc3a718a1099674a8f3e84a30c74b0540bf949e311c67f8a5124c208a428640b791f61e2418e92452425016e0098baa805f1b9437180eb2a2d004e009802f234a016c05f80131e3e004c01788f51bbe02da0bbc17f0d9104c600a859f0d124fea066c01d1e8d01be1a989931336251c49086ed0bb1004e017801311f23fec017801311f2310c066802f002601bc02d80c501021a8c09882531246107c699879d085218ba098cb4700b65332066c01304e203348c484bb16c1033606682d700b601bc017825114ce05dc2d88949064e04c2128c06f0026016c0178271019a0b5c2d880c501023a3454582bf04a22a14098923b227a0c9c4a48947128a21e453a8a19191a269c85c96250646518c67784ff1cdd0946017806f00b605de54294630d9a44f2066c02f150a0722009c02f019a23d4009802f019a23d44168b7d00de016c0628081150a49e40e4832317662ec416b86cd0b621914221889d1752299c2548cb8819b016c05fc02f019a02de02d8cc680df01bc02d802f1b8603340bb8d1105361a8c20f80b705ae19140628081018e553c9479499226501be017817718c2016c14b878d0d46107c36c81591d7201bc39d80bf255634c20bbc05b005e370c06681770dde0ebc86d417780b600bc6e180cd0d46107c06280811062031e6e180c50db6031ca7084d718e104c63f88b7e816f016c098406f8db21dcc9e3901104ca01e202dc02f00b6297416b405b912a00bc062805b149a370c03784fd2b7a1e2c303864518c602dc01780c5112a016c3c58dc309fa293403786452b7a2df42d88c67070a299c53089eb1faa0c9c4a38b4b229a1b2c0708176816f553c44c83bf0f860bb202dc02f2612016c491802f112a0314040806f04a223e4ad08253016d094601780c500b6248c04082f904a6016c17c802f14ba0b5c44a80c500de55045458a6119fe299c7ea8251018a020423083bd0cde39dc78042f9805e2254062806f16f902de06290011c6d01be6b780b680b700bc9848895005e0314040806f2b42016cb234251ab7a39dc94e405b8f2e568402d900109aa0ef4848846102b2308c59d86b70d121a347cb88811fce005478685231981091e80583d907ba0a848d641d3848e092417c82fb1d2501be44a802f00b601bc3bf84d51ba61b844478d9f0e860ebc40f8c9d238101be44a802f00b6031471b83c705ae16c4040806f1232074c5fc8bb31a4207fc47c8a671ff63f54903929c83a70e1c01780c501020c9c1e382d70c8a16c412787fb0eaa08c45d88e8511f210848598ffb01c244d41f08fab1a5a349c36594e1099a31c2037c32718063b3c5ac8bfb16e607fc3668d4d240d016e0628d6f261202da017c02f0752016c1d1405d818e120a02dc1d300b6017408282d7005e0c0c03790450bda2f0c2f68bc5153a01a2037c05d060601bc33783a903a6016c44a83390f3a094219ccaab018e1b6c24183391a5a22048f085e31d22123c4ce43398db6007c10983391cd2359c0399447245e0e941b344838db658b415495e50f720bec124430380de19bc01781d300b6017408282d7218249545d98a9900d22ec43c58a4285bb00ac01385d880df00bc2f8806e84b74614805406f85ba074c02e806f04b62d2a176d6211a590b760e9806f00ba096c02d810505ae00bc5d98a9900d22ec40fbd25f209101f60d183dc80d31b34034406f805e0ea40e9834300ba041416b864b124617b42f8925500de1f143e687cb1696490c03e93a724be2ea203ec5b114ce298477189eb138207dc3098615224604dc161827512a23f240728e110bb101be0e9805d24aa00bc2f88b4b00ba041416b89230b6200bc32590af14c2270430a8135026e448c5358a1114d23b7453389eb1dc648c42f885ed03a60d0c921874703ee0bb4181807d00de416c358883f05ba06c2181c64b05da14c42c685d9260220fc07282dd129e0d02176c55b0ace4c020fbcd7b153901f60e992430e8e0e9402e810505ae00bc8578a6713d649541a1805b0b62192c03e85d901ca252c4a8894d060a0b0c18183e91eca0bb43ff8bc480df00bc02e810505ae16c4918855b0b1a248c32590af14c2270430a81372246299c77181d324aa17c48e9806f045e38b43828f3b1d2d01be02e810505ae00bc8578a671dc6474c37589eb0752074c1a1805b0b62192c257894b01ca1764241806f03ee10444ee44afa3a61c1474b86f9090607dc1e842ed98ce2ec20e9c05d155600bc82481d300b6017401782ed217d074e25781d30752017425f8aab176112fe02e810505ae16c4017864b07461b343e28327251912be02d805d15562eca1d4c05d005e17b4555934f1751074e02d805d020a0b5c0178b89152244a45c38069171623746bc941280d316c43258a490f8a1d2419a8a6714d24a3474b81d31cf63b740348331094a12ac006842b0ffa277c1ae86750a2a48c2176d5bd0e45016e02e82ed0efe) (q (ReplayFast.packedGroup 6 0x2f9c433886d0e8e119469c86390d9109960af827917ca099447d82c105be09f435c885f08f10b7e160827917ca23ec16f42c184f22f9447d8d0f0cc216943f7886d08ca1b22132c8fb04ca343c33085a50fde1b14232886c84cb23ec132827d1b5e217c6b2427d8b4a23ec9568a1710ca563a132c8fb04ca22d44cb8dae84f31e3439d8b8307622fac2278a511a6a09f47eb827884fb48ec5e742798582057c39d8b83154a113c5288a57149e0e8c69a8edd19fe311c5cc8e93088a1f0c3e28be10db61edc3dc82a7095e0ba444e83e1014a0f647cb88930a4a30a400a8717037a3d6c13e827908e5029615382a1014a005428d85250d790ba655287cb045e280c13686a30c72139c043867f05d1139e1ae8559155e0052257c2d71d922f9a222cd350d46226417088011006111416b8be70e762e0c552845b845e3b2418242e185ae2f9c3a48aa5117622f4222826d05c2278c043917718e511163288bce85c3065c117826d060a26342e1855f269a07d2160c73b17060f945f4844517d60b5c5f38aa5089e0e8c5cc82c10b32294469a86b7105a057c22d889b07c212bc43782e0895f1b8495e807709ce2b3c04c924f187216aa170c58505ae2f9c39d8b8307ca2fa42228beb089e057c55283a31732166422d874922aa200c4008a511a6a226c1f783e111321b847498fd7105a01cc170809b0ade15c49ec8af2885310a45a842e180e61b8474985ab095e005486b82a7022622a41eb95af0eea0b82257c185095e0d722ccc44f0e9204345e7444f85ae2f9c3a4882d184221e2160c44f17c611145f583e517d21cec55283a31732294469a815f0dc2116c44d83e10582070c0de84e70b32153c7f544e780ee2b3c150856f0a56054c1ed42c185ae2f9c1f28be9088a294469a889b07c2113c5f18a571dba2fac3a48585105a057c23c8301058223ac41f445b8dc220b43e187c50f6e2f842b78543239241dc2d5444f888a2fac16b8be707ca2fa439d8aa507462e6452b8edd0b0a057c12787fb0ea22f8441a883d0f860c0436d87b70f72150c150933f1aca01da222c3e517d20ec60af873b1706239c7d783b114a2139c8c78b9887630b5c5f38749105a308422d8ae717c608fc5b5415f8e761bb40af42ef91e6198c79f8661081a11120afc4210e762e0c35182d717ce0ec45f5815f17d20bbc2278be50b3e20645cc8327000626845398ec923a2008a227c2d717ce0ec45f584210e762e0c351882d089d0bbe44683b117d6108416b8be705de2f946be883110f321e45f1488d85ae2f9c1d88beb08421cec5c186a311f62f94227cd7d17c6113c43ccbe505ae2f9c442886f8ed2237c974483188421cec5c186a3089f293c67f8c47117a200c193844da172008a177c2d717ce0ec45f582ef08421cec5c186a310de1d1c4428a4f19fe311c45e832704cf42e47ef802282bf057c133844c8877070c620426791e6343c22786610d91057e1d88beb08420b5c5f3873b170610ec1938819173211341f08d0f0b4a16845f28bbf0ed21f4c4428a51149e26ac67f8c471e9e42e48bc8d6b1c7a057c13390fe903310cc8c8444d91e603c221dc8f30b32343c07843b185de108439d8b83086e10ec21c8627064e2e6400a83e511ce1cec5c18be909ce2684528837b044e113422d83b10d8e1afc0e185550cd5116e16b8be717ca2b9c610888516d62f8c9e392e8889b0b5c5f3859f0b362f947508bbe85df0b5c5f3873b1706116c177844d103221e421b843b173200542cf859b17ca2efc3b4883117d2039c4f44831906222ba43ccbeb111a38ec5f582d717ce206443c8be5111a161418084210e762e0c5528be91afa2f8c46e88eb8ed2237e88f8bbe91bb0c9c4428a5114ae293c69a8d8b1dba33fc6238fd7148a20fc7388d6b2172223e3e5892490f30bbc39d8b8305ae2f9c18e859f0b4e219442f8b6b002a2efc95684350ede21e2446c8190b0a1134177845b05ae2f9c39d8b8305820c742cf85a710ca217c5b58015034e4ab421a887997d2072c5cc42c197c20c0416b8be717ca4ba44428a571dba20fc41e87c30f8a1fec5f48be3116a1b843dc82c11e7d20c6b1d88ac90332064177831e85bf099416f481988b2116c36347f197c21d2c5f147b18eb2202c5f145ff8bfe2d423cbc7cf04d91e460e1846e8f1b0f945f4473b8e762f3a3afc5ff177d1d265e786ed175a1cee16b8be70be617dc5df800b16a11c8e366809d12151bb63768b828e2b1be4377c34911351bb616b838b17cd1a4618e963c8c1308641918fa88b9f189c4834239958e08e22b3ccc317d5156e2ad8bde8a6314c45e7455b85ae439a29ac6d50821043616b8be717d6293c67f8c47064e47447648bad17c6294469a923b14ae32346a78aa50be617dc0868b6b0eb225bc118892d060a249c4c5822f009a210451b410d949e33fc16b8be717d622546238ec9064e47442f78023084217dc5a88bdf038a17cc5df8be314a234d491d8d8b154a09341d38f7f1bb628ac07b8be501aa2cdc4208d211fae0d4c11a810c83df0b5c5f388850be61d1c5df83bd17c61d445f28bad03de1802298c5f716a1148e7d78f792819048e1d380e902450cf619e9338897f388c26a8d2d0bd512f65d58bb90026241219cc39b06710c4e3238312897713548d4443d897a32621e2c43f087a005440c87d91932) (ReplayFast.packedGroup 6 0x3eac8058175027e0d9439888d508ca02520cfc3c7055202dc0cf88ab184a23540408493095f19cc5d74493878e02dc154819f1156235404090970a263afcaf083cd0b5e1ba404980df2b3229cc4e1861b025e3b04967939f194620ac2f484d51be9124643e8f970922539a17fc2a107ae0f6c43e8f9729ce315424b82fe88cb4eec019433d8dd20cf222dc6e70f5602441ee407d80fa0f5a227c923174511160408c12888756d4223443ba10e08ba214d513119d0f363748ea8878b35ac197850d000e12c21d8c76b04c10ebe40688d7078a2332196c32d08210e8e21b8f9a872f479c78441d783ae20e21abc8db1da10d3e394872d0da6132219dc8db14c90bc64308f4685df163487c42e987ea0cdc1b683690736087a16fc8e507990b5e2058a96858334b415495e081cf039c76340b78ab602dc5d6427d8552584213cd3cd0bc509961548d2c83df3664845410d85ea202205bc2d717ce02dc3fc826517ca0434337827917d61d2445d903114ea1dac6b98b6b179e17dc0f78b5084f304347a080b6821b04342b341f38f9648aa086c73b016e1fe413282df17d22f9413c82ef0e920cec21487cd0f9607cc086933f04fa2f8c4108fab05d109f63a4826517ca0b5c5f380b70ff21cec5c18aa50ea235f461090311a72065c52b8a4f07de3b746468cff04da08bc4c6842d0b860c1441e892d046207d2086c1f305820b7c5f4827908521cec5c180b704ca2f943a487f90f8a2f8436d82ef067622dc5e7827d14a234d444e83e11f560bc42a39527021a0ba640f82e885e31cec05b826517ca0b7c5f4874904f21fe43e28be10db60bbc19d81f3058210a40e28bcf04fa294469a889d07c23eac36085750a86549c174c0151a5a49ba0f9c2df17d209e421481c50e7602dc1328be50e921fe43e28be105de0cec3e688b7179e194c13e8a4f19fe22f445d8197069e07cc99f8fab08e60bc417485750b561e4c41541f380e607ca1a7c2d717ce09945f282df17d209e444b84290e921cec5c183a716d61dac19385d30fa509f63a4826517ca0b5c5f38ae7184217cc13e41f384ca2f943e587cd154a2f3c329822f112e1cec5c180b70e921fe4177833b14a2362c1ab83510b9a2f3c39d8b830e92362c1a880dd01aa0d3c0e280b7154a27dc22181f307a211fc369812717c63e449cb8ec125450d5e39d832717050cee16b8be7084220646be881f17c50bbe5c18b9905c3000c95342df85ae2f9c16f81c50a610b7e47982c104ca1cec16f8a5506750b7e16b8be705be0bbc29842df91e61b0a160c2d717ce1cec5c187c304f22fa447982c105be0e541cb8b6b16a2071417786c285831f0c13c8be908760b0216fc7c304f22fa413282d717ce22149748ca71a890b063e1827917d223cc1328be505ae2f9c05b87f914ae3b748d086c50b0a20d471d92e884f309945f282d717ce02dc3fc873b17061a8c13c876b0ed21d4413ecb6b177e11845f142798e920b5c5f38ea3110a294452b8a4f1a6a3b7467f8fd711360fbc1704265816e099442282c117d209f431c8279132e11ba13cc0b70cde09e45f5881b0c4d09e605b826505822fa413e86390e9223ec3fc82d717ce1a1413c90308583211442388fb0fde36bc6878663038611e436282fd0356160400a427d8e9202dc1328845108e1f0c47d82d717ce3a8c13c86c91f1a1b1c8fc8e572c1a11e213cc265016e0b5c5f381c3037a1fb478e87f084cb0b5c5f380b704ca2efc8818b6b0f6210a416b8be70e762e0c1328bbf22062dac1ca85a7016e1fe483e8f370cde40c45f5426585ae0ebc5f34259863a124a0f3d0251bce03e40ea415f864e474205bc73b17060b5c5f3815f04f22f941328be904fa096405b8b6b0fae1b6c0f38be30eb20b7c528800317323eac6dd87b7159602941ec8f9718521c5a0f3c15f04f22f9413e8259016e2dac1328be911f61cec5c182d717ce1dc4717886710d2169c2d2831b177e01dc3b781cb173204fc0f3908a84b31cec5c1826517d2057c13c8be517c20b041ab82df14a2000c5cc8a571a9e09f43a488fb074636ec1d882a714b60c0418e886516d607fc12c82f30462297a1d8cdbb1f562f8416b886710da0c0418e8b6b0f3e07fc12c86e1044e1edc05283d91f2e125c3a243a38e762e0c0af827917ca09945f482c106ae2efc16f8a511a6a09f44978d8711f61a8c55287c308de226c44c81c308f20c745b581ff216a401c4b24357858209f413c8be504ca2fa43a488fb02be1cec5c186a3154a169c0468b6b03fe0e8c5288a57149e361c69a8d8b0006353c67f8c4717320ec45f582db216a24bc222835708f20c0412c844f0f86391c37c9081113221d42eb8964889f219c3bd823117c50d5e16b8be704ca2fa43a4873b17062a940e281bd16a200541ab855908b5111647d8315237e1e44a1b43b191f62344b028fae87471cec5c182d704ae2f9a160c27917ca0b5c5f387630eca2efc0468b6a84fb09945f4827917ca1cec5c1827d0b4a4cfc5cc800314a20b0416fc74905ae22145f342c184f22f9413e85a7177e057c16b8be70ede2dac6ed85fe84fb0f8413c8be511f609f43e191f905822f843f681c30d910b0613c8be502be0b5c5f382c116d6376c046875f16a10b061328be90e920b5c5f3873b17061d940ff916684fb0f8413c8be504ca2fa43a488fb05ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x490c6ef805d12065264767879d065e072405b86731dfe29cc4d589c302163104055863b0b62184c7fa85130d9656543db87bf0b02430405d40ab81562f5205dc29127c638fc1dd40ad811e001404980ad0ff21b8405d8781018e1dcc1d28ddf11aa23a4a4c8081016e19cc77f8a731356035c85b810b80e203bc20940d7800a248c197829105e64f8c1dd93ab07c25592063c0ad0ff21b8489280c081771fe43708f6d1d661cfc26e91e11f0e02ec81e40ad8126001405680c681a3190431e8616818f031c04980df1d9e0f8c5eb94d7011d031e049808f000a248c06392431bbe2b4c6aa874711aa020461d8a7514e629dc4f589c31dba29fc47480b7175618ec33985b10bda287c7fa82dd22462f0c09b87051211031e04980df07c60306629808e815f178c0d485e6815b1dcc36c83c8805f21f40174095800a3a2a047c049175d003e00780bc80fb0124002902080bb037c049404591da23e405e8dc717a1005e800877f11ee0f02002c005002e01143b98d33000a012602d81b6808b005c022805d008a00140db8017018a1a8c02d8dc309fa28bc20f80c6808b00140db801304d6016a00bc005036e004c1158005036e004c00b88f91755005e00281b700262f4c00b8bd50092207c410807d008a46945d54045802a00140db801316d20f1c0478bd70ec21f140228b811bde0e1c8b38bab07c220640de91bb08f20c848008075204e16ac362407d800a06dc009801717aa0124410881f002a2f4c5b483c7011e2f5c3b087c50dc20bac1328edb170237bc1c3916717560f8440c9160809300140db8013002e2f543708bd300920aa415382f301821cfc69683c7000a023c17582a7036e004c5b48bd70ec21f143708edb170237bc1c3916717560f84a70888109b20f3c7368014809300140db801317a62da41e3801717aa023c5eb87610f8a1b8455080450f721f0445485491c4a4b7463287f70efe1d1415682cd177a089c03e838703fe2eac8b384e307de2d3c024810b04ba128437c80d712f101f600281b700260f1c5c083372b16580403e849b01a1023e370880b11ea1de4a87873d03461cfa00bc005036e004c5d58005036e004c02280c501021ebc47a8bd3049e2da43a78f11154246949848b811ff637bc5de8327070e222c5a783ef07da01240859061015e25dc07d8cbd09fe486a002c3c7016e0ed404780bd00262a845e8809504d62da40ca800517a605c43668b811bde0c9c1c3857317ae333c040888b07de0fb44868d871a6a362c81989f721f6052c2dc822f00ca0f444e688cb0bf612b2002c1950e36023c05e8013012a09ac36d8005033e020405687f90ff61ee41e68bd70542492c10e8016833f2aac04a40ad811e02f4009809504d606547888b6915420f1c05b827f117629d45398e7b015a1d1c3c2872d1cde2f5c4398486815b023c05e8013012a09ac0ca871b000a120c1e38fed033e106c0568cf4833f023c05e8013012a09ac0ca871b000a1b6c38787111a5a120c6e684910439065604780bd002602541358bd1078e2a2405b8bd5163e020413f819f0ee6065412187f9103e3dcc31488190f860f847d58c45091e1142121c7730dc23b9c6ae81a385e64b743e0419f878e023c05e8013012a2f5458f808104fe2f4405b8bd30346067c1e695990f864df4539419f811e02f40098bd517a60254135819f012e090c3708095011e02f40098bd1078e02dc5558d2d010253849d581a38ff2202c7b987c517ad067e370808f017a004c04a826b078e2aac696888129c2136c24985e3013634220b8c08f017a004c04a826b078e0cdc1fa8a6329b24f8cb0083d7036a46140b88153034603aa04ac08f0127016c05e408f878e0d9404080951a5a023c612809301be067c1ed88b30a6e10a453a845b11025384192846721ae0d32233c3c717561c845d78bb30bda25245d486cd003300645d8445b8d962df419384038e4225221edc0951a5a023c61283db08065384370911d1a5a3d1cade93f088074cec373851f1d6e22021edd33b08060f840cf836501020254696808f184a024c06f821d08520f6c1df84b5154510a6696954311761b8486b87f929c2090c9d543db94ea3f545be8b6517620c9c1c38ad686cb2354399942f0851067e441866f06ca067c2224365811e30941e384af016d0d36121834c833f3c9c46a94d0811f02546348c4108b640f4620819f06ca05d43ef8c6901be21fc04787a907b60bf4a17850d0f521e9c7cb83c710561a84233408f9f2e0254634819f06ca14dc6208175080e116c39993ab011d101e17993c507b5023e7cb819f06ca14dc3ef80df011e133475d408f864a21fc3ef80df078e101c2498f31011d124e43f9258880f037c3ef83c71f2e0c9404a8c691882116c29287c1079e023e203808e833f02546348c4108b61f7c2738f970a62067c04d84928a63139c7cb8325078e235447687df18d2037c3d387a90a621a84047846790fe136c61c87a508cd14c643f850d8b0215fc2f144e7812a31a4620903d08b721f422d419f914631043ef8c69012a067c1538015027e124c7cb94e107b20324583449391da235406f83c71a5a2204192808f09b60302047c0b7010212bcaa18a75175602dc2d8808e833f0f1c46a8c692b5e1a843e0849b092e178a060c0c10e7902561e3801f0dd20aa40cf8c691882) (ReplayFast.packedGroup 6 0x2152008c3a10021057e1c5815e845b10b411644d78dce135a251d1d3094513f6322959c89eb0ef438541db91f6076a19fc073067d139e36d8f6e89c71b849a544d98cc23ffa263c2d30c39005e6968016897b01d450944af804e145a0e7c53f039d12b68f98f8289371b94b0e402d805200b224ac78f0a15088e3c1822289271d54263449187364d8a243c02b1189120e014886288cf514406b445b8d3a4b0a1e4c6db0791114637193aa887b00a42c941b5866e06d2214d1f92361109643e962a883f1b84503441b8a8a125220ac78f29f9104e3708ec2857b0e8430440a585520292042c2bd010907463f181d0881b1b9471144039cb6042a1f1d341018d0f6e36c8ac2879f51240a843cba372113a1e3d26d01ad0f0688780c487673d1406843afa9d202ea1d5cf7d018d0e96a03844e873f51ac2224397a78205421c3cc1b018d0d9660e80c486af123c27a434d9f7e05c2192c637016d0c863ca878f1c6d0b360858151017a271406840179e8e005a000cee9000229ca002c00528c90b2e002893e858b001470e429b800a250a141c0050af90626002818880b3001402c4155800a0552008c00500210a06002947084ff0014954427b800a27fa138c0050bb909a6002828084cb001492d4243800a35b2115c0052185082e002898e83ef0014a2941c9800a51ba0dbc005287d06a600294ca83470014a1e419f800a50520cac0050765060600288fe82e300145ba4151800a2fca0a7c005157105260028bb6821700146054105800a23f206fc0051201035e0028c1081a7001448340d1800a2f22063c00517b103160028b8c818700145ad40c1800a1e8205ec005180902ee0028bfc815700143d140a7800a305a047c20b2a7500c608280b71e12023c153803107c21ef4097889d0a26407c30b4095800a2412047cf09118e3f2a03dc005011e01ea049c80d075e235c3ec8dcf1c9e025420680931a1d025646b8dcf012a1f641d7880d020a060420a82cb058a10f485b86e71c2a4c9204ac7d911ae0ebc40693eb115a4b948c18093919a151c975408f85be01fc78d4081800a4d445db407f91c62a7a036cc89079a0a9c00a8d2d1e1201b203ec78728f101ee16f8bb680bb001402e8bf280db14942bb8f470bd501765e485ed17b1016e7cb8148809334b424e4045aa26178a00cc7b9014a1eda00bc0e901a5004e0028fc10b9e3e6a007c00517762ecc5da8bb72c8e35f41c29351183214043049168800b003c0248f1f001e0124061805d1d9e02f400b801317a61f1402d8bd10092003c00290d301021c048578d8f00d9005e02e8ecf00b6012400b800f000a01ec05e801315422f4403e88e10102490c03f87470ee62da40e48bd5016e09fc3fd806d008a29d453987cb1cf6452400c407d80ba377c024407b801e030c024405d802e1384874805b801e4694024c00500b606dc00980c500fa003c47c80491a8652b202dc00f00ba012402d940b0129017600b84e1009201746aa90e880bb01f405e801300f6016e03e8049002e13840078005124604148f2805b017a2a240098b8116d20e1c02e90ef0ee61b64068405b801e016c024407d80923c84007405b872e0d5a024c05b002e13840078c53075601246ec955d21a601f2024c05b0d46003c00b84e118a60eac6868049000a248c55588712af501f6024807b800a52b202dc04917a201245ea804900f606dc44a80c5001e23e4002882d00b63504a56407b8092001449181b717020f9c0628081001e2f5c6e1827117a6222c5b44049802e004c0db80bd001e23b4270839e802f003c0028923002e2ef400980bd036e037c9718bc7016e593c024808104d201ec5bf807d178a1fec12a8e632c62031a03ec0051246005c03d8bbd002606dc05e8049001e502c12a407b801e005c5de8013018602f200bc049002d017600280bd00260a0a00bc00f000a248c00b878b1a66017427e924b04a901766ec800e802f003c0028923002e09c478f930904a9005e0078017000a248c02d9435014e030c0a8825480b702f4009957a80932aac00740198c7e270c69a8005124645648ae827519e6187c30a83b920661d6a007c07b009200144918019001e095200cc01904f6024a007c01900fa1c6c0e4804900b6003a00cc07d0e36006402e808f012602ac3ce8b168157024c04780ab00320302055c8d5236d023e002807d0e36072405b801900f64a3c04780810ce63bfc53a80d7080501f600c808f2c1201f405d80ab0315034634c83ca80fb00640478d5518a500660688019020a01ec5be8bab0e422d9400980bd11aa2c5c80090bd00fa1d1c5d98bb10f86345a068c019116e39fc0494019800a012403d892304aa56f408580d1003212f2085c07b00920014491808104aa56f414d9499251e1b842ef40d180ba001403d8bb501025264947808f039202dc3398bb317561fec36685b1118502ee0028923009201ec12a40ad820a02da03dcbab00f642fc04740ab91aa024a03dc07b012623546ef407b9756023c0fb80051246020402480ad011e02ac0e495bd016e19cc77f8a7514e629dc73d89c31dba02ec06f8ecf24861d1c06b8ff50b6e16e42d8964f2bfe594455094ff0ff6053c79c8f130572421c212800d00f6034206bc9390bda5324063c6cd178502ee1d280492ba502ae0028923010201241d280ad011e)) (q (ReplayFast.packedGroup 6 0x11c628b8580881f1f7c06b820b02160e7c062838901860a5c3e182cb000a0e140e2840f002a0c4423a8a7309f611cc210847089f70e1400287c3018a1f7c10580d70712030c0e28297081e0054165831108ea29cc085839f09f6113c213847089f7572c00244759a6a000c44d844f07c210cc2394471917e22f433787f90ff61dfa207d187000a0e140628389018607141658297012e0c7c166938102750b360818fb48417001410587e9081d082e002829704160b2c1c282cd063a1fac4729572859b001414b820b018a0e2406182cb070a16ac0a8951d059a3c24188879101a21e3c79e870d0c4d0b3623a87c302160e1400282cb052e03141c480c3041616ac0a880d7015a3ecc5348edd2a3a13ec1808317062211c400a8103035a0b342a9862701a2163c389883a859b19a47cd8fbb11a61fe416644fb800a0b2c14b80c50712030c10587e109f6480c00a44fb83723c3c08182d309f606b2347c8292331189e028878f0a2111d60858385000a0b2c14b80c50712030c10585ab02a2233c06b87c3015a3ecc5358a110c7e082c3378f090d3e0c4423a847b2ae606bc9ff86b10e66163c8e080d100a21e3c14645ab838a239c23d84290622005431394b68777153c2d542978f8600143eb8297015a181c1c583270712030c20780d70f161a3c47383ab0c8a208c4688421086e113c1f388a114c226a41dd8291257215bc36d87c08f17181c1c580d7021605443c5879d81a21e462f680c68f17181c1c5838901860c9c00280ad01360264165878f07561e2c413933c8f1718ec2d880511f6629a476e809b017a03fc9468301290e1614268850e881f3514207829a852f1f5c1658005070a0e7c14b878b018a0e24061879101a20eac3ef86a30f86035c082922914c233fc8c381bf0f3a22fc7748421089e0fe423b479d8cde19cc28b8527145605fc2c947918f1603141c487d702160a5c1cf87c3230e1f7c06b87910cde19cc28b8527064a05d42c947918b1e056c2ac879110061e3444c8a6114d633fc5088fd903621ac23c8cea50f1b192c063478b8d420a5e1c2800505960a5c1c58b8529c607141d591870b361e162f983b28b3701443c7859b14563eb47ee4297a30e05443eb810b0f8601cc03882970602001416581511c76035c0628389018607141cf85590d121e0405e87fb0f0a1084213842d085e113c1a0933f1f5627c43a483ab1d1a29a476e88370ea618123c2c8bd2b8e29dc31c8edd0d82161441d47818eee137439c477f8eaa02f214bc0c50712030c16580050efe23cc20782968eff0e140028073018a0e2406181c5073e1de4038815b064e1f5c085814f0f860b2c12680d70efe1d1c3c791db01a202f43fd88bd14ea29cc53b8e811cf634d476e8fd7106e20d42c5885b046e1cb41c184c301ee1a242f4477f870a001403980c50712030c0e2839f0ef20b2c04d86890efe207c3aa477f838a03fc05e80d10ea61fec45e92492b8d1de6210842708e64cfc22747738a4e1eda3b0c6d919b11d7e03b81470b011d563bb8eb3278e08f469688a48e931a4c298855f8a4e157c2c944e989d21cb239dc6790cee22e441e82b922ee0be40fa47318a42164a390c5ed07551c2e04b809b13451c0618e93fb0b4a179436181271a1e387a376c3e500090f4e20783d28dc7040c0dc8d93033215c40d646dfa4ee3ed2066ce8701991af61de82ca8d73145c096896b016e1064939850885f718043ca831d05f603fc40a82228d6f1e5418e809b0b3a406407f46a18bde0eaa34ec8f31e7e1b222eed4e3059600142ee907d055627f43004699828e02da091c0510966048c24a43958eaa1d440b8434d86860e541a643338666214234bc07500e216ea024c01f0dc6136c02446938a6e153403b425991f60962343c81908ed1a162ad86c28d0717d406146818b4e3b52335d35b0b4a4fea333c38901850a161b4836d0432065210ec0c702a202542f6803901a1078e388870f15960a142a888a70b6e01c40ba821d03c60f72332c4b307a6048e0df81228cc31b7c704465b8afe196a178cd2d05e2179201cc6d90eea1e4c88f84d50071197e28b8e668cbb05d4276820f0cb715cc03b465982a613b4075465782a202542f680d109eb1dec27a46418be2030a31ec5710a66005231bc59329f202da31ac6e529c118c69668b730ede2f1a316c413002518ae3ba86d909aa4944b084625899218764e889d5085608cc17a46099a5a0b04aaa8faa8c0f177c5be45ff8c8a16c489645fb8e1e1c5c3c78aca8bd71e6ca6345df9986175a2eed4e31bb60b2a2ebcb85229e03122e9c5b123262a2a093c3a708fa05f4093402f8db200ba29dc8370a7620f2186c5270b2507d60fa830c89af136c26b44c780e2131a00cc3cd0031173e8cc91a68b9b01c477645bb8c0e19aa2dbc6070ccd13b630384ec82a7181c0a941578c0e055a2ccc6070cc914ae303852a816f18d405b45938c5a02da2c0c631016d03ce07980b68aff197c05b457d8c4a02da0a0c141016d051e0a380b6829b053405b45758c5602da2b9c65d016d15c634b80b68acf1a1c05b455f8d0602da2adc681016d153632d80b68a8b196405b45378cae02da293c527016d14ce34980b68a5314a405b45218a4202da298ca09016d145e2dd80b68a1b1b8c00f84db2351142e41680a689ff15342994025804a) (ReplayFast.packedGroup 6 0xb2c1c284fa816301fc06280d7073e082c002815d01a2042c03382cb070a02c43a387530a4a09fa2c7c20d047a0a22292c0bd01ae503c22790d70a4a154e106823d067914960d880bc85b3001c09c41b1863e06c2119c66f036334b40ac88a48163503c22781c5029e042412693010f8a02ec27d80b1036229cc53b8d351dba454c44e41b19ce222ec33e867b036102c698087c501761b6ca07844f0f9a1f2c193814f0842206445e8e990ab229d45398a7707de3a0473d89c31dba09b413a8065107a254c4ef885b05b2020c1c195c9055202c43db881f017a08cc819861f0822145405c86188163149405880fc8a9f0c5c1fb8d3689f71b6c0e28475103213ec1fb922089f7071434984830a424cfc07480768907549c84b80150a62159c2c944758a4e173484b874883634c043e687cb01120d744c8826d06120fbc42c883c835f263450283090106021c33f415d873e01fc06b80d102160314193806704160014165838502a205740d7866f0ce619e433b8517036211d41ae842d1ce229d45398e811cf6000c227826f017a1d4c11b8fd1070511d603f80d702a21e34002806700fe031406b839f02a20b2c105838502ba06bc3398517036219bc08580d10b1e053c12684750ea602f4a07826f089d11d698087cb0f9a09b41f78fe31d3229a45308edd19fe1cea137d0d704de207c40c80150372040c0a681ac84df435c37083cd0f6e149c29485211032005499f805a836319e4339866f02161fe43fd88b902f602f437087b70f72149c2948521052206c4562844f003220647cb931a8363053c31c864f0c9a1604136812f00321f349de844e835f042c06881510b1e035c0a7878d02cd05ee401817a82cf059c3588d9d141e283440188011a6a33fc7eb88991fb2223a0b3cfe30c9e3a7a0aec10502a2035c068810b035e06c41f78fe302ce05745308cff135227047a7844f0d5a0a0423a88bf0ff202f421086e108ee1edc99f85130c2e14820d8c15101ae042c0a7810904de1aa433c86770362200c21695c70f961f34173426f820a0544068810b035e035c08486af08ea02f4137889d05022984401880119fe3f640d8426f87c20f9c23b847d089e206426e841f04de1ce223ac7fb050222ec1f08a7708fa3b7418089c4881f1b8440f877284473a3444c85170ab618e42f185930d821374a5240998446026435b43bb91e6582c45a83171e7d0ece3db86230a4201da0c8c19106ba008c09b86110a0e25221c5c31f26b90c866138a610b0a0a5e67f8d3f0d8101fe1c5807f052e2e3a03fc20b000a0e2c3508b85038a0b2c303889500fe0eac1c285f307663dfc51583bd019a38dc19081418b3605ca03fc3ab071643341d585dd0f09019e10582cb000a0e140a08067063a0a3cae8807e867f1bdc37f86d10576120a03fc07f02a20014165820b00ce0e140a0831d051e079639080d080ff082c1c28005059605041d78067018a0c9c19f83ab063a58f48fc88fb1bb6071414780d10f8629b496a86c9267e06ac2cf885700fe112458d8289263e0794385855b017a16c4366874d21c10cfe1c282cb041605040338005063a09a4147c0510f2a3b94168828e8417538c33380c480cf019c0a0833f04d20504033833f01a20ebc23a88730d9a02f4105879102a10b4e6c382d2866b29d45398ee305a734d437786fe84170cd41cf814100ce0cfc08580c5075e1f0c1658005070a071410580d7075612141dd82d3081e539453986c11a6a3a342ad44858d12137420f85e3047a34b2207c7a50416035c0e2810b07760b4ca7287f7155e1b042a480150cde01244108ee9277e103a23ac14100ce09fc19f80d1018a0c9c1d787c3000a1e440a8820b01ae11d4870420b838a082a23ac005038a21cc2d7814100ce09fc19f810b075e0eac13485b11d2e156c31c86c10b2615bc1dd440f8c5e113a169c7c3055a01d418b82d308e61de440c844f00060f9ca9493bd166629cc8b78a671ce235ac0c88dc1109a0a4a105c7e704150cd6033833f03f3034400283ab198617b40a84067800a019c19d833f000a0b2c0a080671986042c1d787c3018a0c9c06b80ad02a218fc5248a671dc613840a78109077a02f436683351e4a01a494681f9090a180c2dc83d113dd019e165833f0282001403383e50711019e00282cb02820ebc19f839f0712042c06283851882019c1d584750afe103a23ac151064e16c4339841d077a02f220ec6cd0ff64052207c1bf00a203a428b8fb50d724ff42f0858087130ef40fb43559b0e34d438a433f82820b2c1c586072ba20cfc1de8e36867f0e2c14bc00507560f9486640e9828e402c0c1853101d214a405b420b9e7e23cc34e833f0a9e01da0a0c3ab02820b2ca718297000a0e148c381bf0be60ecc3c7817380a23ed4166812d002a03340be92c882831f5c0628389018600140a081bf230d05063ef820b081e041406b80c5052e1f0c0028385028229cc69a80031136113c1f0868682831f7c105840f020a054406b810b073e03141938297059600141c28fd902e60c4400a8355085211dc0a084272b96113a0a0c151117e19bc33991870a2e05042c043558f86108440c88bf117a35ac227867310060b241ae83e724664ef4599918712c2260c53390eb02b63f54847835482e7054423e847b23f20b4c2108819117e1074337867302e6))) (q (q (ReplayFast.packedGroup 6 0x5743de88070a560d0423f895503aa03f495242d38b7204dc6de42959bb61a4418e961b101e328c3468435027617a49fd93ff1ac62804425828883b7376c47d81c501460c743c4889f2aa2076cb0d8ca3063e04ec2f48127003a137a0f2c07f02a201fc04c81e4851b14a437387b6841310b440382371469028e18e877d0146271c7a4900d1de107763728eee81471df418e81c50d2223ec6ed92bb03b63c74651868d0e010266165800500da0c7403f80c500ce082c1c2838101321e5417d860101460b340a880ff1e7a21ac73e823b2a0e239447886b70b460e7c06b817300434c7c69687bd1b76113c884852900063d1c53980210bc905ce3ca841500ee06fc0b9406d80fe03140a7806704160b2c002838502160b4c028820901ae077422280ad075616c414a8151077a02f403480bb0f1e0b341469163089e1b6c9dd87b900da1eda146c6cb27761ee43db806d1cfa0a2c14683111b310b360dc82cc852b071451583a902fe0eea0eec07f0412035c10582cb05a601440338005070a077433782950c720e241d5864b0c8a054427d81c51efe4ff4238438980fe082445b820b05960e24169429580fe082445b82d304160b2c1c481dd04120b4c03f806704160b2c00283ab077a1b6c3c784150dd6035c08588b700a21384062814f070a02f43fd940f089e0a5445e8421069205440828673069606fc24a8077165e0dce2909594869711dc1fc83ba86931e3c20a8051038a32040a08076852b0c9c53a8a731cf634d47eb923b10822274117827506963d647e48469215a21cc28e82350e5d077603f820901ae042c45b82d309c20314193814f04160b2c1de81f7017a1bac3fd83ab117629d45398e7b1a6a000c7eb923b108208bc161827513023d644f98fc906e60544325828106960d2423488730b66147411a81dd0e5e0a5404384c888d327ac4a4947b0bb110762d8903314f50dce08486a30c090826033800506e6343c10488b286ab16c420e420986e6001403f835504120e7a1aacd0f053508261d584a1000a0dcc165820b00ce0b4c1aa8051070a11a42bf8077062e0ef420984bd0412129c33782f0894f0b2c1b9857f00ee019c002838504160b4c028831709420ef420984bd03e20ebc03f80bd0d9a042c3fd850b0dc6129c45d8a751dc64afa253c2cb0afe01dc0338005097a082445b8d0f00fe055425383dd2b920052274c3dd2b920cd21eec87d0dce03cc1ee44a78afe01dc04d8433066a21f49aa44698b6e06fc23444a1800a0dcc68782cb04160b4c1c2841500ee06fc70d846982fe28aa1bac5170e610dce1ba800506e6082c16582d300ce0e1403983bb08d222ca209ce7d14e10eee02886de86eb00141b988db073e01fc165820b00ce0b4c1aa81510216031419385730aa20eac2d8867306ea02f420e80bb0f1e3c521bac6bd04150dce165820b05a60ef41b983ab0ae616c42a88073000a0dd419d807f089e0014165820b00ce0b4c1aa8151073e19cc7fa81550d963dc21bac00507f624ea1b9cff900090d5647983bb2806273c2d08d0e85a701fc02582d30dda054219ac2a129ce20642be94dc8643149c40c430982a20be62f680d0806302b406b80d10216054431f8dc70ff21ccc469866f1e1200c443e81f9854e20943dc404b809601fc0fc42d380fe0792132cf3902ba1b4c208415d9e721ca439382371191017e30f8a870821012e03f80d702160314193814f00ce082c165839f02ba1a8c02587f90ff6200c40080bd00be0ebc3e2848504ca113c213800307ce54a49de8a7322de06445334265879a435c696838a81631b84209873f047a06c202fc6e10eee1edca3c900e809705741cf807f01ae019c10582cb000a0e1402f804b04fe0eac32280b104ca22f2058c2cb0416019c03f80d7018a00141c28a73000602c2132c0d70c8a109c058c4fb089d012e02f8639041600140ae81c5073e01fc06b80d102160314058804b07da3f5c3e68320809701fc06b80c5073e012c5398003089e166c32280c6809718e41058005038a01fc06b806705960e1473888bb117a30ec337842f089e516416986a3029e0424126826500950b4e32880c684cb192427d404b90b615b4136883d12520d7451e804b0cf6275c27985d1098902c602f820b000a05740e286a3073e01fc06b80d102160314193814f059609341d787c50162309c41a834b06920fb41f78a3d147628e476e8ee305a60d5467f90070942129c43986d1117622f44b282750c1a0dd449b84108163035c3e2863901a2053c2c285870b1602c413283ef04da0a5c2778334852f39c445d85c31179099644d8f6514c233fc73888bd03ea10bc17c40b181ae3f5c14b8a6080bf05741cf807f01ae034408580c5029e0b2c12680b10b0e162c1b983af04ca1f1444c95c714ce29a4216842f1dc63b740448305106e2644184805f04d224421b9c07f018a0e7c085806704160b2c1b987530a490dce03f810b073e16ac2c5858701ae0314193814f00ce082c165837311760a0453a8a7307da0fbc73d89c30a4a09d40328f392066277c30f8a4086e701fc085839f0b56162c2c380c501ae082c0a78067059619f4292837309d2289c6468d3514ee3f5c7f08e71146222f21b9c373046e571c74c835d0f9a0fbc1364525817a1ddc29245ab80fe031406b940f089e166e105800500ce) (ReplayFast.packedGroup 6 0x20042b091550f8e2222130c4bd0065009660f8a4f19fe39c46238a571a9e3b745288d870eba22541938ec903fe0684182919f02d226c41f982b71212018c130883f210213c40124489806611941b18489097f019c25ec03d1f4912260198489097717bc135414d8a2e18f40a64489806611941b18489007a2f042f9826a891311941b18c1f149e311c67f8b851d920c9c5548a57191a29443ae803304d63e942f983bd17de1b3453e89f7153602742448624815f145c3708881015e4782250c5b10c7626d2241c03307f63eac241449d8c72160224bc03307f60cdc06583170afe15cc03b82a126aa580422b9634890700cc19b8c3d26aa461417441d7a0a64984812832f084e075a232c36301290c3628b840d0dc212fc0898b3b255614a4192414d861a16040a680148883145c294840589ae127214fc29f062f00cc1fd8405266e12f4298429f80660fec2bf8573188201dc1508317053e13a2202c03307f622cc99b86990a52149c3d68f971032490211ec4051a5a3eac11e841f10311016370862f110202be26d80ae8713141c37b437796aa0ef45e1436d97ae100c2f983bd178d0dae2be827e86c70f94019432b88560c0e4a9835d01fa0c0a019c03302910c6622095130bd1067619389f6806700cc78d40f1a06614d44fb403380662364056868b26a6344c935838908ca34b40ce84d901e2007c361852b1e7e47e4a8842ed8c664f1400f852a852b19c414a42b38db620740a183db0f720bcc15992cb092e51e428542cf838e3e9210bd1e101d60daa0dbc64306ed00ce0a480331e3500ae01580270052485c54840cba5ca15fc2b991831275022e6c5961713ed00ce0a480330116085c7d187d911de47d436d8cdf115606dc77b80cb1e7d085e019821701163e8c03387d911de2eac5d88bb316fa16c436683270be627dc5d489a10b4e47d4a4c8c7f16ca1e5418c93711e7e0c7c8f7421780661f6440586e10f7206de4778dcf0c1e03c20bcd2c5170d032e16795c90f7e470c295408b91de15146e7403f829a159c2c04033829200fc01985792932022c065928f02f254640db8c09298e2de20dbc06716fa35f4b2641798196019c01f85790066022c36d87df0f1e198410b908519921c3c1f08ef7114e0d8c0f884b3283a05e417681b71cb60c2c6108751149e467c67f905317210bb602889ae819715e4019803f01161f7ca4c83c909421d1c3c7836d110a29445278cff188e2eec5da92971dfe35f4879867d0b0e2e7a045c6db0fbe447c3ba84d503da207c84281590b3612dc2958fee807f00cc2bc87df0db6032c01f832b29da119417684830fbe022c70d8fab1e7e198c69682fe81171b6c99d8405096e022c2768ec0842f22cc10b871085db1b6c3ef878f1ebe0bb2200c5a1096e155a195c6db0fbe575c3dc8f3f0bf6230470d40cb80661b6c3ef803f0af21dd483b9085096e12cc99d82ed1f2e2b2c2214033829215e40198bbb176200145d583850102140489c83bd18822ecc86384a101961b342d88b931fe64a5a10ac67b0ac6184a065c3370802360c10a836680672ec45dd8bab0af215f44428a4f19fe295c6468a51176a032c61d8b93097626642d88e71117a22ec0cb835d068200cc5d986cd06ee3692019c9d309762eac54c8d8b09c21c6c019852509962d945be81ff0b460caa065cbb117762eac54c85790afa22145278c4719fe29446c58bb50ff2431c06584d50dc2164c5b28ded05e62e4c3dc85250f862df476481ff1ca605ec2d1cc490a0d166e28b855b0bc5164e26a918c8b0f17dc1e2457d8e8e029c16284d50dc212146118e0e891b2e8455a869b065e42e424644df89aa1b846f6448d8c8627da10ac2151e7d0d1e29d84de865716c46858d8713ee0cac252848d0df6182c1a345578a42155a17bc5171871032e26a9175063e1182019c4d508c210343c1868d063e056484891751f2e032c17b803307bd15e68b48148807f0cdc2008d83007e110a13cc87f04f11496370833708023b6c35d8d2d05525562285d1e123f65842250c545094214843d944f38be62f1226fc9e5107912f60a3900a894f0aa402d44838db61f7c23a8545094e120c290933a8977156c2a2851709421604290814726764cda253c545116512862ad854508ff145c2c9432d8aee4f62195c32b06590eb626183ac88e315dc29543af8bc6179426d86351e8d0eae29080b700ff01fc0a6961a8753322c5bf439f8a561f021c4cc870bc90db6280814885a719cc81842958cea0d72144c44f03124a52143c4d5102e1dec2d38eb322ea3d8c120850f2196014a105c3f5066e0db41b4839b27c658020cdc59f003e3e5c7a98cad0552066c1fc857922e61b120f2c6d90eea12ea0edd5bf0bc505de03b817706d1063e29b869326b60c6c3ee818f08f9015614382890f2a01520eac5210f7d07261b3887d10fe478438b8637096651e20d2c0b70b260694781415d8c8a468a051c019187902661fa840f21ae206400a814d1ad101fe0a3828d1ea603ca036ce4b0f6d019e036807b01320b2c002806d063a01fc033820b070a0e7c05080d7014602f40f286911bb60f840ed83af052a50dc2d2859f267e0574146855b0a2e56e20aec0d10e9a1b34062844f08420c9c08482d302ba26b44a485b1018d0576062844f0006289c67889a1029e0724ae681350522)) (q (ReplayFast.packedGroup 6 0x21cc2e48d9b208d01be05d802501420344193817103fe078c3b3805701ae23ec0e2806f0c721914342406f804a1b3c36880d7064e06340ff806f210228645108a23188e248468a85d9221a2b8c06a83e1089e04948df80f702062cdc00a8227083d01be3e784af00dd078e8be9046833f251c50c899327721bf20c6c1ff0fa20fb479740af80f6009402480af15422e045e98bdd17b6019c0508bbd0ec622145288a4f1b0e34d46c5800319fe311c4978b9701622da46f7805702be42d46c4919f148a3b2406a8bab07c208bc18288fb038a156409291bf279102be0128049015e019c2f980a101622f2c5e18a9d16ce04be3b281ff04ae29446c38d351b1621dc497923b216a31241178487151902c6405877d016102be05780488197156c28b85e4815f17cc5bf80a1993a1dec27a8f1d048101260e3827a808f14a402440358ab60bda019c3f9033d009601983e5004900ae40c8015037a11da012c0330056102c0128151018e02bc70d80470cb6530410d803523c212cc17c4047806600ac20580af1c3618e406580250142042c22280c702a2011c0b8814f0b6219cc2f680d1025e0f2422787470eea3fd477480bd0da629d453982310ff63a0473d89c3254a1cb430a80b9031a085430e834e825f009401580af019600cc050840b1c361b6c3ef8337006a084c10d8095073a56cc0a28d2d0a8e154420240cb8066102c76681e2815f00940638151008e05c40a780330056102c05d80a102160b1414d8445025e0624227820b0196083c05e8517015d083e3fd8ab2819700cc20580a10536111402382c5021605c42d78873015e02f43fd8eeb20a502be065804700661b84057891f073a220445191e123b2110414680ab0a061b8c96c420b8c7616c43398ff51dd229cc53b89c31dba448c30a8137026a141c382817b121220dc1838504825f00ac0238033066e04bc0658317092e228c32d857f073a36fc107821f12f904be015802500660544023812f012a247c9818dbf188216dc9f2821e825f00cc20580a10536111433980c70c760cdc105897d025e0e7450f84831386108470b4025806600ac16b8024812712f404a402b80660cec0498033014200aa049c02504ba024a167c70f29561c62049c025059e0c240128093105a019c0238895242217bc5508b8117a62da449c8bd5064e0954a9f8e531bde08c435981a114ae467c29f8d4f168605a43ea4309804a024c01988f1008e2e143ec8fc50611097601988f1008e337c12e8dce8613450ca27945707950a7e36886f884bb26fc68741e3804a00cc205829a808f0d8c023803301423e94019831d0f2a23c46d98360833f206423c40478066011c1b1819f015202520cfc025018e0d8c184404786c600cc19d802b80561b6c3ef8025053e05c42228151018a042c0a78067064e031c0d183d3033e19cc2f685b10c76078c0688747099602f43fd82311176349c7428a7514e61b4c2178e811cf6270c59b872d143e365410a80b90c3900ae01280c5053e05c405d81ff088a042c44a806704aa0c9c063802b017a08c43598da529de289a015c025088a0a7c0d180c700660fec03380c502e202ec0ff8151005619cc2f685b10c76190406884d5008e207c96c881902063eac69685e6808f135437082c50b26089c17987c10a2649cc20c86130a1227ec023897b04b90a7e01280c702a203140198067070e0a7c3ef86db0bda03443c7870f0cc217c425980c31e8e048a14fc0250216111405e87fb064e05440a780bb014e1b341aa829f089e109c8298e8514ea29dc11a8ee31faa252476e87092136147421d43558ce60d521c3c025018e054404a83bd05f10096012833b00650c361ce92e6804b00941b1914285a71b84186878309aa15c4240402588ca00cc207802505a60f4c2328363070e0f721e9c7df00660c5c32d857306690e1e36d80331f4a10543c783d285a70d8c7208363097e009403383f31f4a132c2f7838721e60b4a265c6db0fbe1dd48a39077210a207c25b84b3159614ac3df43f380ce009436d87df06c612fc12a8b8516da0e5c5cd8327045a2b9c4cc819f14ae293c0f18c8d19fe311c85c834113a60fcc270877517de4c4c838834e897f009436d87df006611941f984150f1e0144330870f0cca12cc7a343d38cb60f4a19ac6db066a149c2e6402b862e15fc01543d387a6386a10fd3e301d6087c37380750f7e16dc294448981523e920ebc66f0ce6145c2f1402586c639040eb836317da11940198025007a17e45e1402583ae00945ce842706c6119403382551afa2fe41de8fa483af00cc23281d7081f00f41f9c3631f49075e1b1802503ae0f7612a83ca83af0d8c0128067183e1194084928f14a2293c67f8c4707ba0fcc1268c1f14a2293c6238cff1356465473890b906ba0d044ae897303ae0f2a1f9ca4f19fe34942f792da87bb2e6c85c8261884e0f1461d4025804a0d8c7204025804a0d8ca7d402588ca0d8c01984bf091211941b18c1f149e33fc130802500660fec981891f1b7e31049f18a1d036a580421088190cba34941ee95c8804b0d8c232848904c20ed40848c1f149e33fc8ca85ef004900ae62080330dc2067c2078573066a01da012cc1f14a2362c3ae8d8700562da40128b8084c3307c5278cff14a2362c3ae83b5021222545548b6d04c22e1419381ff004a) (q (ReplayFast.packedGroup 6 0xdcae040558b6203c201bc01d0092008401b8067004a015405693dc8093019c012804917b62f4c5c0801d17ae2a840108bd1185a307c326863f0c9e294452780ad1a6a33fc6238bdd125e4654136815f1fb20d72024c0212b82019c02440558c8a30b41724049806e008486680951f4a17bc1de8048806f00942338021804a00740108b8117a62f6c5eb87c5175600dc49c8e5316d209ac5cb800314a2019c60f403780422f4c00e8bd707c6019c0128bdb17022eac3e28aa10d4630b460f8a5114ae293c6c38d351386000c6a78cff125e226c5cb83ef04d6257c5b48def17ba42d472982db098a09b4117887310ea1b3c382899906ba38b40d08515016a19f430d402180422ec400e8021006e029c02580ad0c0e001402a8645185a2ed202ac025110a293c05685b1180e1b34744404b804a591c5dd4037803a008401b8025000a17cc5da8c2d1752520c01a4037804a2ee4010ccc300de45c4012806f006e008400e804b00a901be012801d006e029c01086a309c2019c442805514a2295c5278aad17fe2fec6008bf91a6a3b746468cff24763f5c42094f51afa09b445d819700de165c2e186210e5a20f478b8231035d01be0439177068d0156053888514a2361c6e88055033a0c9c4428a511a6a48ec4978a4f188e33fc52b8c8d1dba04bc76491d10e46300c3e2884104da216c0bd883680ab0094053888514a2361c6e88a4f19fe295c6468ca1182a301c67d88bd2a0a22ec36681970ad206da01bc03722e2009401b801d0096007401b827f110a294469a81e31df209ec3e281c5044500de0128021003a1384033803717fe2fec60093c300fe015444285f706ee0b1202ac02517fe2ab45288a4f1a6a33fc6238fd7108239c4764826d0c4205ec45d867b006900de010801d0bee00d42d880370c8a30b455a836d025e2dca01bc02509c22af41e38c0d182a2d744428327077a294452b8a4f128e2ddca5882531b0e362c6a7910d20de068462480e3006d0086012801d1c6e44040338025170e2e3c00e8b8b185a191401a401d80ce01540a4801d00aa054406382f900f6009402a80c5003a031c04a832701ae054405d882d088a071c05e806f02e21e5418e82fb0416014430083a701fe3cf4209823b2a0e0082037c6cd159207fc5164055803a3e94033801d00aa2e045e98179004a2f6c5e88aa1038e2f543a5888514a2295c5278d35191a33fc623892f1fc648f41074055803a570400e90cd00aa17bc5f7807b004a1b343a585ef15522fd48a1888514a2295c5278d35191a33fc623892f2476027473c890a80ab009400e90cd012a17bc1de8bf500932aa40978b6c803b019c03780bb009201541348149018e02f413d86cd018a23ec193824102e2376c128842107c2022c4d0810701aa25ac0be8351019a007474389930192251c2d8855b04e60c92083cec526dd0156024806f017602f436680c7018a08540b1874f02e2052488180550f86171c37a819e80ab00940378049017a02ec3a781710b4e1b3406380c501ae23ec881831d04ae1f0c06180e1043e07c40f585b10b8a156c35f86c70aaa47e4349854d037a0b1c12e83e7089e0a3c22a8819086601546f8810704950a3e1eb94dd144a398212ec3511b5a22820f5c74f02e21b340f5421f86a6341c37e4163842a169c0378049017602f436680c7018a087c24f85c70baa27dc4a38a2713260d4c0a481ff02e202341d68162843f0854024806f017602f406380c5043e09040b8814904af082c88142418d9a07fc87d8aa7143217244a3421f842a01bc02480bb017a031c06280c301c22a9c0b881490d9a440c04687c30ff243846f085b10986166a10ac06f064e0312105c31d074e0a3a0f5c025018e035c0a488fb22061f0c0ae928d0ab618e48f7415b8ca2112a03fc3ef0ca6038c89a406f809201bc5e9893902f22f545c08067004a2f6c3a58aa1110a294452b8a4f1a6a000c6468cff188e24bc5cb809d041e056c7f083ef08de156c28b8d3900fe12720bcc07b17b905ae1f78d3902d61f4a037c07b02f201bc8b8418d828e11bc03f406f82f2012403785a7031a1d1c90885f716aa01441558511099a28a40f58bb0831b00945ff85f716aa06344428a511a6a000c5ce8bb111f641f40e2855b063e2a2c1f091be82f3012403781792856078c279820b00ce2212105ca5114ae293c6468cff188e17cc5e68d35247624bca158d871ba208520f1c025187d05e6024817903c61d2c3b2820a83c70124037817903c6063410f819d98121b34560888514a2361c69a887726ea24bc91d822f0a3a067210fc18d009222145288a57149e361c69a8c8d19fe311c6e8892f247604bc10582158d9a0274107cec91215082e2d38b710f2a01441558511099a28a40f58bb283c7009460a8c07004a1b343a58abd031a04244428a5114ae293c43b8c8d19fe311c04e832713ee16d42a08ec906050636002834d20fa0aac30089fd1bb505e6037804900ce05e40588a4b110a294452b8a4f1b0e34d46468cff188e3744497923b1d9217dc3918b5682f31d2ca1640b1804a57c2057c5a723de1b246fc831e80df44040128b91009205e45c78067110a35ccaf3806f0c8a16c40128a91171e2df4171889080df156c83e8b7c809302bc06380c5009202841348067016202ec050832701a205c40ff814900de) (ReplayFast.packedGroup 6 0xdae00e83638f0e00da0e0c09b003a099c5be801d0136099c0e08211abd22eaa0e0c01d0136099c5dd801d0136099c09786db0136091c00e826717260ca4aa0800314a229cc44281c10cde22ec5d98bab0e3a174a0e0c7870b4e1b040e087ed05e20844af7807684cf169c47d91d50d7e070c18f87ed062a1a02128c8fb04b24cfc12842478136091c00e86d90ee2099c19ac03504f5099e28b8eb90082032a0f7c7710dae1f5caa881ee848f091c04d801d04ce038c5dd426784ce091c04d801d0fae063436d855b0a2e160419286390a9a1a4c29483b305423e5c3fc844307be0f842108e99025d099e123809b003a038e36d87d7031a11d440c80e31d82586c298803f0a6e0cd43494247813600741238bbb17ba1114110c5f304422f32123c09b048e113c0a4801d0fae1b6c062822111f6035c0018a73084e22f43fc889f0f721edc56594790e2d092e0018a7313420ca4213826705c1091e123824b025d0d561d2833b80062944442831b8676523a125c24716fa091c125888517260cec5d9424b94a2000c5c9422191f6156c8f782210a9a1fb2123c09b003a1f5c110824b17122dec5bf8757110a293c6238247133e2d82123c789048d092e00e809b0fae0884125831383c608f2125c01d01361f5c11082470e8e221452880030749091e3eb86db161e258a110c8fb0ab647bc340831b0d2503f63ac875716cd00de3eb8036813703f400e809b0fae08720b9c7f91ee503fe8a18fa5012a447c01c87f91cb903f607e801d01361b5c565908881fb026c05cc01d1f4a025420687928137007404d825501fe03142228149089e031c0a8814f01ae17c42f6832701a21e1c05c822114e502e6068878701ae05c405e814f1fb248f4118807f0c9620b41108979134231fc59b842d060a0b24493898b12ae013407e90ed146e16d405c913507c20fb40b9822f0ce60c4c45d871d1291088632586eb105a34d44e1889d07c205cc2d88673044105ce28b8173048e0c5431e40ffa286026c416824b06aa2fbc5c28b6d0eb2221452b8a4f1a9e323467f8c4717de2db43ac821f0bee17cc9898e6b1d9225bc49680fe86ab026c2f7824b905a2e045ea8b690eb2221452b8a4f1a9e33fc6238bd1247a2da43ac823d0bfa17e47888e6b1d9225bc07fc305105e3b8204dc0ff0292026c00e41738fae1b6c28b817307c24cfc56d83ab03e2154438c41738a2e0634123900b0a6618f41c9881910223f4a04dc31d018e05443c485ed012a03441d386011e7a01440ef824b013605cc25b849881ff450c07f8f1a85f708f40018b9681ff0d5400e87890db61f5c07f40e3831a3b043dc87b707660a34153852707f2038a07fc31d1f4a025407f82fb239d091e0c683250a52149c7cb824686ab0d545f78b85043e2e6c1a9c00306a50d562eb83cb06aa0d862f7823c86ab17bc0018bd506a7294419d888486a3213c36043478136203c52d4243a4d61cccaaa9513048508fe11f882108660a9c8ef433b80062684170871f24c1016e37084070e8a107c228938f1032016a012c0250d2d00c60128030862f00942dd4309804a1662009c0250025003e012800e860f00944544303804a328217bc02525390a06012828085cb00949e542e3804a520a121c02504850b6e01295ac85af0094abd42c7804a4fa215dc025250507de01281f6853f0094a79429b804a51ca147c025270509ce0128f3484bb009455e4181804a0602082c0250209037e01280de81af009406b4257804a2e3a069c02501a509060128b5c847b00945ed423b804a3032111c025180d087e0128bf4842b009460a420f804a2f2a105c0250cd908060128bfe83ff00945bb41eb804a2e920dbc7d10f2d06be3268ea2834306341ec8cc1103218f42938324833f17e4026419d8fa2226c15d86f882fb1d2c4428a4f19fe295c6468a5102fa0fac82e417d9a6a38043a586cd013a242c0bcc4271ef500de47d961b10ce21a42cf8036822700943c18113087e18b20b1c1930861057e3e586471d4504be0128bb8820f1df43e1880b2575038e02d8014819b23ecb02831e8067070c019408b82da1f1404588750da242e4024895d130626cc4fc865500c60a4c1f8842710724092064cc2d0f8a307c5288d35113605b43ae8999013e29243238849183e295c6a78edd14a2361c3ae82bb060e1bfc41f83b109e23d52045c16d0df214f415d84c4806f0c5400a40218b4e1dec433401d804a007401080bb006e07dc085802501ae031c05680bd0d9a1f14062802501ae0c9c0ae403780ce008401b8151018e02ec00e810b018a17c406185ed01a2022c1de82c48117009406b832700fe030c3e281510c96226453385ed01a2022c06483bd02e103267ea8ee303fe0a7c064403780ce008401b806f92be052201bc01d06d6009401b8a731476268401084450176035c00e810b0f8a031c062814f00de299c77189eb01160c9c85c8e7100fe012413684a30ca212ac2da80dd0bb103260ff90811892121a037c025088a035c0a7923b00de0c9c85c8e710091022e1f68201224101be497884104d901261ae817b0ac2416a01bc025004202ec06b801d02161f1406380c51b0e34d4001889911363a34227814907c2174484081710a2e156c1d7823c8043009400e8021009200dc5e88bd317b62f5cabd80ad0c7e019c61640378042))))) (q (q (q (ReplayFast.packedGroup 6 0x30241258b9e83e74a3c05680370ea230840b58a5114ae293c69a8d8b00063b7467f8c471fae339c5d38e712ac23b243fd87f503e60bea102c03f0abe00520e5c0710fc60bfa074c3a7038a13ec3f191870d260fe40744141874e0d22026c037080600dc5c5814104ce025c0268c0f033f239c21b8fe8809b042401b8c03171605041a68417149e311c67f8a57191a353c5b98759046225bc7358ec9125a0d04417892b04be31640264141812e007401b8403074e071477c878f02820eea0b1c2a304ea25c4102912f082103ee11a8f3906fe03ec3ff4097812a039c04b8109006e0b2c0cf88b7015a177c0b18aa917de2fc41e78b6d2626105c0af896f064e531c0e58a5114ae293c0b590331dba353c6468c47054601941bf89bd13aa064c0f084310e5a021c7e6852f099206be275883c82c7042404b819f0bbe02b4165801d0c7e06bc0b18b710ed6072c7518d39173e1f0c1f082cf8db607e421b86091e12234c93793ba82c700dc04b82cb082e293c6238a571a9e29446c58109033e177c056863f035e0e5469c83e707de3a8c3e6815f116e17bc2fc832719ca0a8c13a89bd125601345b48231298e14bc0b1837e835f00dc706419f859600dc08e819f170a2aa48388bef17e20f3c5b693132062105c6be832712de065c52b8a4f085a05ac6468cff0e5a24b42b6815f0fe9067e1658037033e43441b28b89171640c4a1d8d7d14ae0b3c527419f8596067c18b8b71064e2b9c3b5822d02d6293c4b78cff1fb2465481b87cb035d0c5e1658037072a105c3fd8d7d14ae293c81882cf9dba323467f86770cf21fec2fc86ab123a1cec1a0823104ef274c1a7419f859600dc6018b73082e1d641938231298e295c527896f085e10b46a78c8d19fe24b41a0882f1256067c12f426798062e845b987590395025e04b80e786c2087a04bc2670bbe019c00e8037012e039c5f78bf1079e0c9c0b580ad02be2aa46108a511a6a3f5c03289cd04ea342c375826b0be6191420e80dd00a9039e25d809784ce177c0338037012e2fbc5cd80e717e1025e03380370bde2f5c04b8ec717a9099e033824d006e04741338303043e088c11d87511afa09dc442426784ce0b3c25d8b84859f099c01b8105023a019c1d3824d059e2aa48388bef17e20f3c6be8885064e10b42108a5114ae293c0b58d351dba33fc7eb82fb0a5a245c29d42fb84da216c14b883c859f12ec133427794ae293c8188edd19fe1aac39d4267806e047403380f504ce0a7c1118d7d047503d6033803717122e2c07a8b7a84cf00dc08e826720e20b845cd4267806e04742f783cb21e60b8201bc067006d077e1f58649113906ee69a915d07aa1c8a01bc07b006d05fe31f8bd0813713347e1409785f62e0201bc01d006e1dc404d82670d1a025c13d81258b4e13542309386812f1a3404b87710db202840dd8103036217a49e8807900ae077c0928c971d0e05fc1a886c284cf00743b887610db23c7400a92911956447c75990a515ee00743b886d904ce1fac25c902e84cf0074128c77110d60d5c769424783e22b6a01bc267006e05220d6c5c1117500de04d8267017a031401b8247003a00cc13d80c70b620c9c12889f70d961f5cadb8131086a06b2128c9a1064e09440b88c7f084206b436d87d72b6e04c2133c31704ee091c04d801d04ce0c6c185426784ce04bc04d801d0f0e169c13b8267059e091a18dc7870b4e1a340dd81030d8217a4012831b09f2258a167c68d05c62eac2fb8b4b0376040c36085e9004a0c6c02884f916ca0b3c3ac87c31d450c6e6409553024909de13b831784ce45a213bc09b003a099c1238317061609dc097801d17560c6c2fb88850eb22d1213bc7870b4e1b6c3eb8d2b2c364dc43db886b002a15dc13b850e862f099c5d98267025e007404d824704ce0c5c5d5831b2356221218dca511a6a3a343e186db1a56586c92643178f0e169c15584d1002a1f5c9b8426784ce00dc123809b063610d413d81ad8d1a06f447d810327f61b0c0d685a502ea0c5a18dc2670626099c01b809b003a09ec47d81c502620c548df859507c236c453687470c7234e2133c09b006e091c00e8033838200ca093c1c106c500ce3c388fb04ce049c01980530702096499f845f233900ce13387870b4e23ec2878c8109a20c5c00a83150065096647d907d038a46fc18f412784ce23ec12c831d011a0c5c0e18f8d006500de19d81490676113c0628037048e026c0e081bd11f6035c00189a1065202f4222868d04f64fec081831b0d86169418e8127062d0cee19d8bbb067604bc19d8b7d06aa0cec1a98bb286ab2e4c19dc03701360cec0e09098867700dc04d833b17020704880433b806e026c1aa833b047a07040f1433b867607060de88fb03810d560de88fb074a07062d38cda806f07042278149003a026c06280d70006268419480bd088a0c6c3c48036863740740b841c186aa070412b8223041e1d5c4428a510be60bea0e0c35527aa0d540e08639063630245d38bcd07ce1d5c69c431b86aa070431c83a507ce0c6c69c4355813600741aa8363025d0d5604d81c10c720d541b58b7c86ab00741aa90ef03e234aa1aac01d06c62e4a0e0c37716fa07041aa8c09042a2e9c5e680030eae27a21aac377025e07041aa437783824f540e083130136070400e83a5000629444428747006d) (ReplayFast.packedGroup 6 0x1b4c25740839ce248f41ae402380a21e3c1d3824d01063f64217885b14ea29dc7428e811dba089c1be883d051603dc2c2820d0246189a000c001010e257c0114001800208f40588001047a008c00e808701fe078a000c067010e008c00e8193000202e407d8a911722065c0298b6115ce027c5bd83a90eea447c0f28c8102b24b64154933f1f2e12b20cbc023003a021c05f83a881f702e4000819303b203ec577802681f7008c00e8087017e009c3b48b4d0bee2ef205fc46109aa1a3499a40b98002008c19a80868003008c00e808701fe4f540118087003a03fc05c8193213200dc0118087003a03fc0008631004f22145288a4f1a6a362c67f8c471fae3f840138e711d9203ea000c3bd0eee1e040ac8001017e2064135819f14c233fc0d79199032e1fe46968f471a4622ea0d7c777077a4f440d8419f95160f847d5823f0361032e32285b1110a26645288a4f1a1634d467f8c4705ba07cc06540bf864e02fc5ca864500fe1da40cf400185c200043fc866f0ea9067e442815f133234e452783e707da33fc6238a9504da032e7388ec906b902fe5508b97177a027c75040b9810e0424011801d006e00d428b859b0196136c26e8f470716065c318888501722e445b080bf19ea2dea05cc037010e008c01a801d0b36136c0658f470a2e13741c581970c622214528819f000602e45d3419f806e021c011801d0b36136c0658f470a2e13741c5819704a600d405c83a4832f0e9c3bb83110b1d064e01b8e5b006e008c00e80871df203fe64e92d9223d02e62ad8517075d021e0738087012902967d98192810f3e940438023003a1dd43c9911f09aa32a44138f091935021e03380b9023a021c5b083c1006e2e2c5738b85004600740cb90e2810f0254011801d0172095401b811d010e221431883970e6a03fc28b40878046007401b8a51149e34d46c58cff188e009c0cb8631014a3f5c7388ec9148a058c5cd8b6d01f62f440f9817b052e22ec9a6866f010d065e5278cff14a234d488f87350ff2145c01c88bb0f8619cc0c9ce8d17a1058e7eb8fe3232a0d748af826c817302e401140fb9332057c49240f59fae07cc420817b05f5029601b879917e1021e3e1826e8047008c0438097848217dc11e4087812e02940cf8037004608ec12b8087069a097c5278c4714ae32340ff82230ea20c0c10a90310cde08c47e88b36814b00dc0118087012e330c14d40878046007404b8141062501362ed8615026e0f42011c067004500a615c81f51079008e02680970d4600dc0118a910c0e0d945c48b91110a43446be8a5114ae293c8188d3513863b746468cff032e00a40af89991cd63ce41ae83410c3e276c04380a504da39bc32486d31a7214540b08618814b22145278cff1cd60c144f0898b06ba276c1a08a57191a3ce430f815f1dba29444e1823503ea192441e8d390b220584132861900121452043c7cd106e0adc44d402980462e2402680970c0e2e4401b836521a203d46be9031032e22145278cff14ae3234351802916c239ac11882ca80532e0400e80e92bcd009e01380291b11008e07a804d012e008c0cf8087181202949c58097009a008c04380f5033e3024052932904ce0072052c327110a057c4cc816b14a2293c69a8cff188e3f5c7388ec9206d021e04b80f5033e008c1da804d0ea230840af8a5114ae293c69a8edd1a9e32346238fd71fc2029407d8b7922da2b04118826d064e0dec4dc89d1032610c40f080871f9a14bc39681af069d03ee6108a511a6a3f847eb8a4f19fe362c3a8815f0ff6266445d867d064e39ac6728924814b30845288d351fc23f5c5278c4714ae32346c5875102be067c00e86eb049a02945608327206603ec5af8141213103ee193826d0ea203ec0b140a5849a30845288d351fc21d440af8c2114a234d47eb8a4f19fe295c76e8d8b05fd008e07a801d009a025c3518037015a0c5c5588c09064e0c6c12f8b7114a2293c3b5896f045a34d46c58cff188e2914764802308421b6c5ea884103e640dc0bd82970ab24d343e195950a4214a47cb933f07ae02941ec431b862e0c2c07a801d01d2025a18bc0970ab603d405683b5009a1d446108a57149e3234623831706362de48b68231064e531c07b819303c2118a18dcc21149e33fc52b8c8d0ea21a8c3fd8d7d20620c6c19dcd7d0ea21fec81881971842294469a8fd7149e33fc52b8c8d1dba362c420923b064e10b467287f5046a08c4496431b832e3c44496842d0fe90c5e0268c2114a234d47eb8a4f188e295c6468d8b0ea2025c07a80ad003a1bac126831715820c9c52280e916be2f74903884103e60a8c07d87c8862f09346108a511a6a3f5c5278cff14ae3b746c5826b108248ec17fc32719ca08d20f9cfd7108248ec13640f583e6181c07a8b9083e7013404b81f304be29445278d351b16000c67f8c471fae339c5cf8b630ea20bfc7f0815f04da4a3c11894c719862cdc5d381931e2e08b41ae42ff84be29440018b9f0ea22d8c5278cff14ae323435180ad174e1fec6be9031032e4a3c118822d059724b43fa425f95ce30845b841f3803a013404b824d03e6097c5cf800314a22214994826782820c2a12fd28f0ea230840af816b14a2295c5278d351b16000c76e8cff1fae339c11a8cc3174d08d63a887fb1ce20bea0f9c24d009a025c35180ad03e6)) (q (ReplayFast.packedGroup 6 0x294469a8003172600c4171802711322eec3e1814303f2207400983cd065a5552018c001000a00dc4428a511a6a2ed454c8bab03e6000c5c98a4f188e33fc52b8edd064e05ac00e8007015a2eec7388ec901ea05ec0b1835d052e2ebc2ac85170fe64d345d487c30bea2d2c86b838a800f00040038148805b116c1c540078002001400e86eb000e181c0568037025e2ecc5da8a990ea23084193815f14a205ac6858d351fae09d47e48bab05c601542f980dd083900a60698242800f00040a48001177600a43518007001200b4000800517662eac3a880cb067500b60008037176900a6000814900023c6a004c001025d001e5be800180ce001c004895f000e00040638009103a007405c815080470fdc49a4009800e330c0118001018e007401480950002001c21b80ad01ae054431f80c5064e074c004800102a202b42d88d2d05f21b6c056800101ae054431f83bf1b9a1c0c04d802d0cde144c3e18f4c8053025400080d7006e031c0628023000e0c9c03f824d086e02b40a8863f003a02f408583a7005203443a9805f059e00c41f087cb15b610f42e9405f8f861f848c38fb3267e06fc53484731dba0c04724402d8db60b3c0fc933f08da475a014c4370f1e014416693bb1d26234c6968c79099a0efa011c007015a000406385b101ae054431f8037017a042c062814f089e06a4194800307ce43bc043916314ce298403f8a3b01ba1b4c36a89a900be10ac4c2802302e20e540fd802d21ee0bbc09a87fe804700040a780bd0daa1b4c22e89710856035c06280031476054401b810b049a021411282b5055e521cae685890f3500267d5833d07c2091a003c001017e041407d801d0052008c01b810b018a001c06380d7088a020c06881710eda191408883b50db21bac0a78327045a01fc004867b0cfa0d740f9826d14d23b7489841118f96162c98040098c8a16c438d81ad11761f2c3e68a7514e60a8c1618949138617fc4b08a1f0c264b64245818505b22502003c001088a00dc0118029003a03ec082808301a202fc0b883b50db21bac38d810b018a053c06b88031002031c2d88327000e22e433e817b011207cc5338e8112920dec1148941001217d42584007864e01fc32285b11002200c3fc85ff134229cc85c817b011225740f98a6714c225244e08a1f0c2604e424580071281020e36c80d70eea13546cf80c703da3ae43a187f90c8a12dc696849b267e3ee43e18082817f00a4082801d004602fc3bb823f0aa606c413d4105803a00a401b8001088a03140d1844f01ae000c4d087770db20b84589926081f7007401186a30002111406280d7009e092c22740e18a6e1f8420040298002031c01b810b017a07dc01180c5023e00a40b8839501c2034402780d70c8a16c422287fb029e0c9c118822d00fe349c74286d30daa10bc07d867b06ba01640f980dd14ce27ac73d85d909ca1cb207dc0d70c8a11143fd814f11760a040d68a7507da1f2c73d822f09260c12070c0370002042c05e8029072a05c408f80c703ee1bac01180c509c2013c2d884450ff6053c06b8327046208b403f8d271d0a1b4c36a842f01c219ec17a835d13aa03ec0f940e181ae19142d884450ff6053c45d8281035a29d41f687cb095e09d47e48468809f03a402783210b99013e28b80e907ee072a014c11f000200dc08580bd03ee008c0628029018e030c08280e904f616c4070824d088a1fec351814f01ae1384193807f024619ec33e814105920d041ae8967125607cc0d9804f14ce29844ac86b501f204420a0c237085a3a12074c5170ab61a4c1ba875e8053093408f8001018e00dc08580bd03ee008c062810902820c9c06880e90ea6035c03f84450ff6053c2d88645024619ec33e802914ea29cc7ea8e811cf6252469a90331e722104746832b087a3122014c7530ff639c4044834106ba26440f98a6714d227ac73d8edd04ca00a406e84ef0bb1048e06b86450b6201fc22287fb029e22ec14081ad14ea29cc1f687cb1faa252413a843d1892015208fc001088a00dc08580bd0ff6031406b82e1089d04163f1854e804700040a880c70046007408286410002035c22282f90e6a145c72e8038820b00043fc80b9a23e0be202dc05b054e047a041c4212b8d008e01b80010046042c05e839502e211143fd801d0dd60544062814f01ae0c9c118822d1d0a10bc063807f0bda08c43fd808314ea29cc73d8d35229239bc7eb88410da612bc05c40838ff648f4041834103e6274c07dca671cf60d3a011c023012902e632587fb01621f2c2c6930081631fec117826d04ea020c7e48a751cf611a479c851c810f0ca41f39134804700040a880c705f20e9c000815101ae031c3258445006e042c05e87fb020a0074062841505c2113c011852d0f9601dcae381bf08420d2a011c00101ae053c0628037021611140a8801d017a031c19380230ff60b8422784150f1e01fc1d381090c9604140438a6119fe22f4041842104da0d2c1f681bf15b601dc24a81f11f3d021e03f864b0ff63f5c0f99229045e20cc0418a751d02021c1738d9d0cee0c1411b842d06f5021e33c818702cd020e7ec8082804701fc325824d0ff6008c51d8a7305de39c417d87cd07da46d415a8ada8047138403f864b0ff61bac69a8fd703e6210411782751f92008c0418a751cf63ce428e89f708d2) (q (ReplayFast.packedGroup 6 0x48e3b880d90dae3c1c53741158c8a0436550810c80db01b4076c11d22d1029667e826280db0474036827f000e22145288d3502be1b8408a80ab01da20744af873f02b20292076c06d023a09fc4428a511a6a057c0768122822b001c08e806d04fe22145288d351b0e09340b380ed12be3e92076c11d04fe22145278c4719fe057c05c80ed02723002076ca4f188e045205cc0070e36303c0a18ba080db001c16f882d02be047403687c30172069c4428ea3149e191467f8c4702fd02e600087dd08de202c370877d214a33640ee8eb304e6005469680ed027901b60af882d000e0b7c08e806d034e22145278cff188e05fc033929b000202e4138417f800e1c6c5ee8143172d05b608e8fa482d719140bf406d90161b840364167a502000c44c889b02da09fc5d08b95172e2e7442084a9067d057e000811d000e1b8428b81670002001c28b815f023a1b840b5957682fb000428b86e12aed05ae0568441083613020afc001000e047440586e10a2e057c0b3c7a5008e55da0afc00102be001a0b1d3030001057e370828d2aed050e197842723a242e43da4125800202b43ba86d9103a07446ae92cb0e7a3c1c26984cf073d04760008007023a1dd436c814309aa447c3a1882125b204942b58e9d040e065464e8f1a824b000488f92d909aa1dd436c8ed7184612cca62411d823a050c032800701a7207437080ad09aa062c63a85931396034c179868b0f723e6c2a482ec823b000400386e100ca135408e8125110a09c43a387390589047600384d50dc2019401a811d079600141628885149e33fc6238dec828700040a1800682b30bcc6ad4143801609c2045ce71011504365ee810d172d05061628ea2824b0494443413990862f72092ca4f188e33fc5288d35000e37b4091cb9725023a3208fc78309aa10346968eb8822b027c1bc9024821b027c5eb40d980021b64af140cb8ef607040928287063d01960e3800780ca025c07d80070196019409780dd021d019608680652bee0362032c065021a57a406cc10d1755019600080d9057a03ec27080cb021a1bac00380ad0d1643045da825f14a2342c69a811522b22eac32285b105ba2104545915b17660f840328dcd065e01ac4e680d5083904560868b92821f0714473868b2572543498840d98196001c05680a701b204360038105998603ea07ecd57000103ee04a80f59e363e9406ec00b000103664428a511a6a519c9d340cb80f6001a03ed3e1000100c61718ea2800f01f40188bb3000e00c4a4c800117260cbca638dcb16c901f60189499001d015600087d70db60a343db91e1110214c410991fb00fa1c42026cdcb000100c60188223042a01340188007047a039c2f98127041d013611d829f1af900c60188c0915822e9c06580d9181e30843a88a5102be34d44e1915917ba19142d8885d22b638b413a832f2066424c02a86d5026e01342b2935e81b300c4003914317ba049c94d40cb819600c45d38c09181e30845288d35000e2f748ad8ac122b22104136832f14ae323406e8bcd01b22de424985ea81b304742ad80d901e314dc1ba40d9800204749ad94a91c0e4784294855b0a2e18dc192854d24fa036206ec0010016292a065c031000e2f741109142810b00040e2839d025500c60008031019650e400580848197000401880071226021c093805e810b0214062c751080502fe08a8b72810f03f45e2876f16e100c6033888514a2293c69a8cff188e00c40bc80bf2ac219ec1978c3b23a2409404390f3060a0d0408780f90b622174078810c817f00c4033800700be02e4093827a817322145278cff02f204240434031910a293c033805f0d4600c204ec0010a2e01dc10581d12982160427b94da812714a49794087949e311c67f826114a101fe000935b00ee082c10d800103920dba01bc787096e258a00ec18f00010026000839b0ab600f48f79103098e1a4a003c007003a2ec4003801d1776001c00e8bb3000e00745c9874b110a294452b8a4f1b0e34d46468cff188e37447008009037600c2003c22303d608541008007047a1b343a586a3065e22145288a4f13ee16c4018401d80be1a8c00e8bf918022e745568bd3006e29445278cff188e00240184037800222142fb942b007a2d52018c427065e33fc62380371dd1007602f86a3003a30245ee8ac1174e1b343a58031065e22143e28a51181e27dc2d8807e803b0074042c00117aa523c2fb803d16ad00de8e88d6b006d007602f86a30d9a1d2c127888514a2295c5278d87191a33fc6238dd1130e0274033817d010a0074213848c803b1a8c3a5888514a2361c6e88fa702fa007403fc07f010609ea042d2db065e1132041c0010ab623ec0e2839d031e1b0a03fc0010ab623ec2d381c1015e1b1c013846b031d019e0008b97074a17dc01e8b4880bf024c0004037a1721fd2018c6cd0e9622145288d8726ea3a8c322801c804f1f0cb0d886c803b1d2c4428a511b0e1b3469a819d149e3a8c44d932707d62594252822f0b960cca004c17902fa3c5c977832f084e49841e2903303cd001e11181eb042a080410f829f0e9622145288a4f19fe311c45e83d50bfa0f12001c3430003000c0008148800700045be80090002001c01b8bb500061dac3b48b6517522eac2fb83bd169500161de82d2800700dc0008bb5000e001400e86d9110a) (ReplayFast.packedGroup 6 0x2a2c15f85b10c8a342c16e8a4f19fe270c6b98007076a2ecc04f88911cd63c5c030867d06ba26cc1f840b781ea001c05b8010807b1a4c01e40b78ab6145c3814011802201ce005812e80230044039406780160b8a008c0f50022002c0338bbb0142002c28092112a7e0b8c5288a4f1ae6256c6c38cff1ba22ec400585011a72270c68587cf013f000c15f8007076a2eac5d988490b6239ac78b889102d2058433e85d90c32022e0e7835c80cf000407a8007031a00f429b869307fe0a84b00403d80020cdc0c6803d00cd00460088073801645a2008c01101e9019e29880b7040a14844b4405f8ab611fa01ec001031a0aa480586e907fe1f6c0ea400b8002001c19b83f5073a019c905893d28aa0da403980eb001602b41ac8d29086e054c50e81b905d611ca005c001000e0fd419b806728aa002c02f803d00ae07141ce812b0002040c1fa833728aa015c1ce920b00e6048c8c384e30181019e00080070016019c04f808b047a00f40f1409f80020e741fa80ad1a5210dc50e93e305d60dbc23980ef03721962045c0010016019c01e808b1df2027c32285f302ba30b45e1409f80062a845b48bdd17a604dc064408b80ce017c351800b013e022a052c0a51569027e0008007001600f42f9855b0a2e0ebc0b6408b858a2a845b48bdd17a604dc5eb8ae7185a1f145288a57149e361c69a89ab1dba33fc623889b0006022a033c001000e02a41fa8067086e3e94473855c80cf0374000800704d602a400583f50be605b411f8485071620648c0400b8016019c02b8001000e0fd47d281c511f602148df81030261019e000800706b200f2005c001000e0e741fa80a90d223e92004c0010a2e0fd419b81a0800f001c0058081000e002400585008013000400482bd001645a2004c00b000e14040059169000e002c0978009015a019c5da8bb10f8a033c53083bd175616c43788bb30d9a0cbc4a3400b813e001c7c98001013e001c005815e813f00246618095000202a40338009013e3e92033c07b0013001c033850100ce001c040800900ce003e1de91688013019ca4c8009001d05e63a8938a80cf001c0bc80671f2505e60008067000e00f40afc1370be605761c78b66826f0e3c5b4410180024d6c03b821b06ce21fc8ec827902020c7ca51830f230e0b52091c001038a074490486db061a160c8c3901280f3207c2938ace80cf00040918271000202a418980010152048c03386d90eee01e2033c001015242640008009015209fc02f8123049a019c1b6813714ea29cc53b8ee31a6a3b74078815d1d1a17cc3e28bc282bb000c8ac80a5177a2f4c3e2889911360fac323833f09de20d441f880310b503c62ad80f0826f0004004812306da019c8bc80a900be057c2f98a9d17861f14197842718763ba433780f102f20574746817b0da2141c5308983026e26a4158415f8002048c02f848500120db40339179015209fc38d86a3049a2a8496d8bd3117e22f46b5832f0f8a19bc3fc80f102f205ec044897502be299c5308ee31d0206444d4823907060f0c07b82912b8617920afce011132077c323826c81e3000405480f102bd048e0be812304f60024003805f02fa0e14047c00104320c8c0e2817f00ea1f8438b854b0aa212d421286c1042e0c7c152808e82ff00049ad817f10fe381a0bfc00104324d6c70395dd23c2461c03b849109ae51dc79884488247000401e812282fb00040048007023a0b5c05485f302db0b945e6416785ee17dc16b415f8982011c0be41238f1e1b6c19c411d87220bda06ec4890001010608180411e8e3c7471040098012001c78d80810a0245a4008c00105561e5400840098012001c06e83910481037600480dd0625043e000935b14661eeca4982fd0fc90026000805f11f6001c1c280091f263ddc01e81c500ae04ac0818131062a11f423d83e126b6108427f8a6c8013017c003838500120434697810f27660456322831d11f6169c04681c12206009c3fc81ad2b8e19bc210842923dd043e1c88b4e821b00040e28ddb0d2204340d5844926b616948208a6c8013017c00383850ab6043413d88fb00110436000866b0d2103b600095b300e201fa06fc39116a5034e3c38f9481971674407886a80db00041cd92fc80cb0284065400780da0c4c0038065024a037a032c06d062601b410080650476307c5278a51000e037c9eb80d3000202b403680070016090407685b1047903b626a8c47138607ac1978201015a09744fb8d750d961b3c4af881d0b26272c10f822705e6144c9318fbd0f7203e421183070a92141c03b823d052a0ab42bd40df80da0c4c036821503d6001c06f86d90eea0a7c19784d50b7e447a06fc06d00ca08ec10a81eb000e080460f8a4f19fe311c26f406580da0194189406d80da03b2067c2e3113102e606f9409019d01b60b6800712be01b204fc10f04f501b6003811d00da048c05c8a511a6a027c3e18899022a057a05cc0010db222143a3863104f601e639c821900f1010e000918708121b643bb80430671027e000812300da047400383db0c6222140af810d074a000408e806d000e0f6c318888514a2191468585b105ba293c6238cff0172027c94d415f80da001c0b681598002145c34a859a82870acc000412380da048c003413d80021dc436c83db0672086445895dd0fd904e6000830d04e1)))) (q (q (ReplayFast.packedGroup 6 0x3ca03cc00b080501ce0038027009e03ea030cb6900162d3c4428a4f188e295c6468f111aa63ce439686d3082203e4392403782da03940ae83d7028e57b2019c0330016009c02686db0fae001c0ca827b0f0e00dc06981cb02da00ec03b4033804e002c003809504f600cc071403d807a033c03040298dc200b4072802901320814957869300f22062018c8fb005a032403e803080c303940c681290079009e013805b8016025a014c0c90a620aa48058fab0aea27d440c40278016069c01340198dc2032400c83cd00b5009e0138061015a00a400580730732027c171895a813f002c20187c500a101ce003800b01ca03240dc8437230a008c7d581e680cf002c88a40618016059c013c0270071017e005830a80a3002c29c40278052009c0058f932a7d009e00380c9005203ec06688fb00a200b400580e514a234d444c805f0382169cb0d8015004e1b1c0cd8df108d6068a02fc00b04f501460038009001618e4322816b169e23ec0578dc8809703240da8435094d00a60148105015a01ec02586450016100c2fb8081185a2d52025c029020a2eaa014c0290073002c1084031827e0c7401581c308de0d1a014c00704d601f4064800b01ca00a401886450b6222647518a61023a34bc4da80df022a09ea018c007005a002c004814d023a18e4751402d88660a9c0ef4029800e09ac00587c30bee00a47288b5e80530254881827a802301ec014400f8cfa10bc45f400d903a1a2c242955511a5002e03980f50022001c072800d00721b640058747033e03fc318400b81ea003401c8159001e002c0168501006100e6003800d005a1b6c0e981bb032e34b2016c00d001607ac8b4400f801a1f0c0078143001e03d400687c30072001c008800b03520394280863102b21b641718d3907c209f4221400f802200b4007803f82f202fa007c02d000e03d40068011001e03040d58d2d007e079434588a4801f001c07a800d0022002c3e1800f005a019c2808d3907c2039401f868b22361c0c178824910f601ac05081f5274603bca50403f800e002c00880f5001a1f0c007802d0a0222145d5800b00c22eea016c007001a1f0c0728041013e07ac0ec81ed03f2062a007c0e5015a156c0c0800f0a6e1a4c0b681d9016e16a40c38447022e078414e85e90e2e123c075400f8a2e156c072805f0b0200fc36186bf028e150c2b7816d03b201dc00a8121016e0a640d082d4801b002c0fd804b005a0034005800e8097003407a80070f86435c0cc831f193a30e41608014805b0b8c0a0400d801645a40fd800b002200b4033889914ce2eac2d885f3014e3b8c0528a691dba39ec7518bb501ea012c34582f1039a2ec45d986cd264e1ff494684a506620dc400683450e55012e008800b009500b600880a703f603d4005800701ca1f0c6488645033201442808d3907c207fc549868b0c12446c016405183321f0c07a800704021a2c028419980223be43e2959280a3010402882f1079a208c9dd955503323b02100c011152607fe008800b123507ee07a80070ab6145c1d7800b002202b4025414180160044280814083f31c5ca3c84b5212e03aa008c07b00210006186800082ef05dc00041f5a3f6000204cc0990001028e051800083e70a14000402f805e00020f6c323000107ae15e800083cf0ba400041e58b7a00020f1c93d000107864bf800083bf2874000401b803600020ecd20b000100ee01d800083ab244c0004145828a0002035c06b000107462c18000836b06d400041cf987a00020e5c1d1000107262b5800083773b6c00041b99a5200020d9d1d9000103ae07580008363478400041af884a00020d5d01b000106a61ed8000834f09c400040a9815200020d1cadf00010686a468000833f4d84000419d845600020cbd5e50001064e86080008007000c424418f992a00020c5d2390001061e9698000830b4834000417fa6b600020bed5b3000105be00186a682db0ffc000415f94a600020aecd690001054e76b8000827f371400040ef81de000209bc35f000104be1b380008257000c10140e786de0002072c3370001037600180e4819f0ff400040c987ea000205cc35b000102de10d80008143084c000409f8432000203ec39b000101061d08000802f0e7400040118002001c19b801100fa02dc00b87710142015c0204017813e0c4c0038011016e002c2d387d7002d02de073809f816e426400080b7000e0cdc008807d00ae027c3a38087008200040088007066e01f405b809f010e1b643a380d900161f5c05c409f800202dc0038337002201f402b809f0ee20324020d01b00021dc436c833700fa336428681b11a5a010470780eb102e2bdc0b787ed04a1027e00080cf000e0cdc008807d0016140404f40cf8002001c19b801100fa002c2808885149e33fc06480cf117a1fe436d862301d1033e003842100020cdc0c6916b01d1032605b8fa480fb00041d08219064601f205bc0010022002c00382bd0a0203d42d380b7019e03245bc8bdd181219143ac80dd1d45033e00082bd10161e1c06740c981ea028406440dd8f86005e0008787057a0cdc36d81d103a6033caf780d32bca586c03b813f002d03260008011057a032400591ae819f00043eb86db2b6e074459540c98002002c00882bd0a0202dc07a80a1013f2eac442800b00c3000c5288d351d1a) (ReplayFast.packedGroup 6 0x41e42844025802a001c0b88231072a3a0473d8e6f0e5a130c35287248047005401380e50ff639c478b88bd001e10841ae802328da09b2010c0c90db6005c0f181d9028a34b428f809a803b001c00a800b004e1f2c3e682310ff6113c0c490531c52349c53a8a7307d61b4c73d89c304da1cb44e88d948037001c03e819c8033002400380bd03ee000c0058015000e00642ad84450ff6013c070844f031205fc8298427003629d453b95c702e20e547408edd0c7220d439b85852366030a00cc015000e156c0c984450ff61f0c36d804f01c203f40bf8171046200841c2838d025e030c05b817c8007002400a800b000e02f422287fb03ee054400c86730c7e3dcc45d87c30f9a1f2c53a8a730db639ec4e180fd02e20e543149149018e005401387fb0b62287c0b08003076e1d6c1dc86d31185006600a800b000e002428b8151018e192c05e84450ff607dc00c8ea52b8e19bc2108427089e027c01b401980160054003800903ee1b6c28b80c702a2138405e84450ff61f0c3e687cb01fa05c41ca82310032030c1c68021005a18f40a6809f013a05d400e832106490086003844f0312560a00cc0070012145c0fb8445017a042400b8019005a076431e809e8033001c0058015004e192c3fd824f089e06248298e2907d602c453a82751d02253c95280b301b90056004800702150026003814900320054004806103dd00660048015027a1dc40d98007002a00243b880d9043a069c3f5817c802b001c0a480070016006406380150c8a16c400481a7002e008447d806505be0714134802501aa17644f58a6711420f84b1e84770d220c5402b8d93026100960e2800900ca005c096813b00ae04c46ed843302190086003800b002a031c00481510cae17b443d80d11026419c0b98444803300240d3800700120094083880b0f86006422788fb0042015c03d84450dc2005406380850062040c113841f2a2a36aa012c007018e00240a885ed038e034200ac007029200240d38083000e031c0a882f9012a00243bd8017015200bc28b84d503b5002603d80070292002406480e5002a009447d802b2c3606f442989950d8d00ae47d802d0fae1b6c06480e50f6e188c0518a5b10321164229859f0a3605da004c00700120522012c00700490026003801503aa05c400480c7089e111405e802b024e034402b800704621a0c018c00b11f6005c0e2808501ee040c952813113420c5469a95bb08f900ae0038015004b031c0a882f90fae1b6c3c395ef007e072c0d8817d012900760b6815d028e46140c780768013001c0a48009000e002c013844f018e00540ea81710dd6111405e882d0db61f5c0c48231084e009461d8e8514e60e141c68d351356030c8ad91130106054491489150a5a01fc00e807101de06c40c28092804b00543fc8054803b005c0764015800e052400e8033007200c400a827b0192033401688fb002e4fec2cf802a802b032412c80530382169c06488fb005a033405780150d8e009426881c300ee154450a4039800e00e40b8801d018e16c42278033017a02ec36684450312109c11889f722fe26841c2838d254a030c07b838100ae021201cc007003a00cc05e800700fa031c47d8445021a00e4337827b011a440c8f78555021d00e6003800b004e16c405d86cd031225244fd8645089e0a2450f87f9100a201c0998135011a0d7406881b70e9a43d2019c00b004e001c00e80bb088a02f441681510c7e19cc01983b501ca032406385b10bda12844f38a61141a48a40a58a8b0fa2000c0b2816902c21ac42ec8a1f0de6270c1048a731fb22a0a019c007003a05442228673018e16c40aa401d806600f40038033088a113c0c4801d02e2001c05e800701761d3c21386cd0106030c39b89a5191a39bc3fc827b11f6169c057890f0d25007601988fb00fa007408685170ab63d2c2c040338012001c0a880bd01761b34222844f0312031c02684e1007605c43a78231007229d45398e7b129234d4737872b0b6600cc4028efa809b001c3ce403b81520252019c007001602ec0a580328073002c003802701761b340ad8209084e0f5491e88bf060a0bd44ea803314ce39ec4a48643215a369a019c0070016009c05d915b1c0208ba013c007029d002e06b8007800e002c0d34007800e009c00580c500bd001e01c8033004e013404380270e8e002c00386db03961f5caf780d302da01dc0ca803a809b0134019403f8dba034a01cc0270066001c0af8087007e03243a386db005a072c0e987d72bde065c06980770076012c0488015039e114c0654033804e01443a5805e804f016c0198007004e002c07286db007207cc8c2900b1a5a06ea01cc0330072002ca198a511a6a02b41f08a8b175500ce013800702be00e421b81df00660bac064802d01f6239c29140398016025c01c802700160204005800702be3e4a01cc00b034e00e2030c0e500da1b6436b87710fae202c179896301321edc3a08d5d185211c201cc03900cd013e36d80e5009e03a406782a12ab24b1a01cc03900e600cc4428a4f19fe29444e18d351a16009c00383b502be018432285b115163a3416e8079108226640b7816902c2017c2ec935f1afa39c4217808a80c322145278cff17ae2f5455090f3133235f4738842f00c20d02039c0730071027e36d85210fc20dcc84b83250a32)) (q (ReplayFast.packedGroup 5 0x3e0038149000600240068029005a026416d814c801b002400380270016005422280bb0f8a00141628171089e031c00680d104d2003c2d886451d1a00645338a6110ea1b3c36881fd03d23b8c4f589a90cf619f466a90070bb20c140448059016a036c1178989022243ac45c83c2801f00340048003000a02ac370851703662202006c009002a001c013800b0006111406380bb0f8a00347468a61138233fc533844f000a0b140b88189084e00847748c3b03d235ac33781910ff230e49af85930a264d5a006c007089e111400a800b0006001c06380bb0f8a00d426a81512452298467f81d71dd100160018009000a207400687770352054c3478d5d0b9e07740218013091e139c08984b8801b001c0018005003a031c00780d10bda00340a8401d8016001c00180090176001440e80ad003a1b8406385b10c8a22645338ee313d6003c068827f04d217b480385d902a2069c0f880d512be1214020868b01ce0b1c038828e801f000c9eb80058012001c00180050352010c0a440058012001c00a80270016111400e824d0176001406385b10c8a3a345338a6914c23b8c4f58edd19fe2704738800f0046034413f8269200e006402485d90da225b44ed83890256018c27e4023800e111400280c7004605240058003000e00747468a6101ca1b8406484a1023e0542011c007002a009c00580050176111400e844f018e16c47468a6714c233fc4d48189084e00847388c3b1dd235d40078d6b02f606444c18f4f07860fa41494021802a002c50d8a48800b001c00281490006001c06880c70bda0544078827a800b0014001401d802a002c00180070f861f140d480ba8007001c00181488033001c00580150176031c134811a8007001c00c80031986054406382f9015a330c1848095015a005c010801d0fc2461c3f1817f037e03bc0be81830276055c0d8401d8012008400b8cc30db602b4011887f0362064c22d801d0966026c266851f0d3e16b405b813701720c640ab850900ee04640c14023910234b405081f5025e12dc0bf401d9b9a06c436d87171852123c0224019800e02f405d8003004e002c00a8007015a330c0a88069018d000e004800703ee000c06880190182015c06385ed02a209ec00dc01702450066004800702be01f406385ed02a2023c3414003802a0024003800b017a07dc36d801b02e208c41ca8019018e191427084450ff6000c74681ad2b8e299c33d867d085a39ec13b83408007002c00a80070012000c05e81f70db6006c1ca81710032031c32285b109c211143fd87c30f9a1f2c00e802d063e00840618053071a009453a88bd0046108425b85a10146) (q (ReplayFast.packedGroup 4 0x1402b80090dc2071400b80850002040c96c81010026007c05081f5036204bc51f94790a962bac3de82a5063d004e001807502064b6400281d11b56147c12240118006001402b80090036069a005c0070016031c322800300160014004877503921b8488f862b0ff21c443e195c6801f000c0068159001100360058007088a113c0a8800d0ce63ba4539937d0f86001c001821d001100360018009000a145c32f81b10366011c2948707035e01c415d81a48013000c003800d00de0034004801100060024072800d000a1b84064802d086e0e8c4ca8fab1a1100260038003001a0024037800700b900260018007001a01bc00a800b0012000c003800d01761f140568151000a052414180c70b62207437084d50b26272c17985130f7248c418385490cde01dc6328f9b05a210e422b8b27025d003600480270006001c005801501761f1400282c502e2111400683b5003a0344055800f002605440638269003216c43228e8d03fa1b3c3688a6714d2298433d867d034e27ac76e8cff138208cc2ec8e71009201644ae89db01b642ac27e85131376044200ec00702920054013800b000e000c063800f001a111405d800502e203240fe866f187235dc696801f2016012c59d816309d9004e00380150016009c22280bb000a05c433981fd018d) (ReplayFast.packedGroup 2 0xe052400180010192039400496111cce01ac0f1825a8003001c0a4800300120004092800500ae002c09c91868017000c00481430003001c0a48007089e11140078427001600440028057001200048c3800c8023069c001400d800e000c006800f089e1114213800b0022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470951 : (runProg 6 (evenMask 217) (s2470951,get4 s2470951 0) p2470951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h44 h58 h59 h61 h64 h91 h106 h107 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470951 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z863,Z3746,Z863,Z863⟩,⟨Z1514,Z4152,Z1514,Z1514⟩,(R u44 (R Z2245 u43 43) 44)⟩,⟨⟨(R u7 Z294 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z994,Z3898,Z994,Z994⟩,(R u1 Z1644 1),(R u107 Z2409 107)⟩,⟨⟨(R u107 Z504 107),Z3313,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1163,Z3975,Z1163,Z1163⟩,Z1837,Z2568⟩,⟨⟨(R u70 Z679 70),Z3517,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4052 u106 106),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2004 71),Z2682⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2845 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3782,Z895,Z895⟩,Z1534,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1039 117),(R Z3917 u106 106),(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1696,Z2432⟩,⟨⟨Z565,Z3337,Z565,Z565⟩,⟨Z1212,(R Z3993 u106 106),Z1212,Z1212⟩,(R u117 Z1886 117),Z2606⟩,⟨⟨(R u71 Z723 71),Z3574,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1415,Z4086,Z1415,Z1415⟩,Z2048,Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3830,Z937,Z937⟩,(R Z1581 u91 91),Z2333⟩,⟨⟨Z391,(R (R Z3236 u59 59) u64 64),Z391,Z391⟩,⟨(R u70 Z1086 70),Z3937,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1745 u106 106),(R Z2483 u108 108)⟩,⟨⟨Z610,Z3388,Z610,Z610⟩,⟨(R Z1263 u91 91),Z4013,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1925 6),Z2643⟩,⟨⟨Z778,Z3620,Z778,Z778⟩,⟨(R Z1453 u61 61),Z4105,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u121 Z2107 121),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2902,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3873,Z977,Z977⟩,Z1625,Z2369⟩,⟨⟨Z437,Z3297,Z437,Z437⟩,⟨(R u7 Z1124 7),Z3955,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u6 Z641 6),Z3446,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1307,Z4032,Z1307,Z1307⟩,(R u7 Z1968 7),Z2660⟩,⟨⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,Z4133,Z1481,Z1481⟩,(R u107 Z2214 107),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2829 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3756,Z872,Z872⟩,⟨Z1519,Z4157,Z1519,Z1519⟩,Z2277⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3903,Z999,Z999⟩,(R u1 Z1655 1),(R u107 Z2413 107)⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨(R Z1184 u32 32),Z3979,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1847 u108 108),Z2580⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1378 27),Z4057,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2019,Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2850,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z900 27),Z3787,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1549,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3204,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1048 117),Z3923,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1707,Z2439⟩,⟨⟨(R Z577 u108 108),Z3352,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1223 57),Z3999,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1895 117),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,(R Z4090 u32 32),Z1419,Z1419⟩,Z2059,(R u117 Z2730 117)⟩⟩,⟨⟨⟨Z161,Z2890,Z161,Z161⟩,⟨(R Z949 u91 91),Z3839,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1586 u91 91),Z2339⟩,⟨⟨(R u65 Z403 65),Z3257,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z3941,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1768 u43 43),(R Z2487 u108 108)⟩,⟨⟨Z618,Z3410,Z618,Z618⟩,⟨Z1280,Z4018,Z1280,Z1280⟩,(R u70 Z1941 70),Z2648⟩,⟨⟨Z787,Z3635,Z787,Z787⟩,⟨Z1459,Z4110,Z1459,Z1459⟩,(R u44 Z2121 44),Z2766⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2907,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3877,Z981,Z981⟩,Z1629,(R Z2378 u106 106)⟩,⟨⟨Z448,Z3301,Z448,Z448⟩,⟨(R u7 Z1130 7),Z3961,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1804 44),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u6 Z650 6),Z3479,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1318 u122 122),(R Z4037 u106 106),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2664⟩,⟨⟨(R u65 Z832 65),Z3708,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1490,Z4138,Z1490,Z1490⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2836 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3762,Z878,Z878⟩,⟨Z1525,Z4165,Z1525,Z1525⟩,Z2289⟩,⟨⟨(R u71 Z308 71),(R (R Z3103 u108 108) u123 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3907,Z1004,Z1004⟩,(R u65 Z1673 65),Z2418⟩,⟨⟨Z548,Z3321,Z548,Z548⟩,⟨Z1194,Z3983,Z1194,Z1194⟩,(R Z1851 u108 108),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1385 27),Z4062,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2033,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z907 27),Z3817,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1558 u32 32),(R Z2325 u125 125)⟩,⟨⟨Z368,(R Z3208 u125 125),Z368,Z368⟩,⟨(R u6 Z1065 6),Z3927,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,(R Z2459 u64 64)⟩,⟨⟨Z583,Z3375,Z583,Z583⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4003,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u6 Z1912 6),Z2621⟩,⟨⟨(R Z760 u32 32),Z3598,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1423 u91 91),(R Z4095 u32 32),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u57 Z2070 57),(R u117 Z2739 117)⟩⟩,⟨⟨⟨Z187,Z2894,Z187,Z187⟩,⟨Z953,Z3859,Z953,Z953⟩,Z1617,Z2346⟩,⟨⟨(R u65 Z412 65),(R Z3262 u123 123),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z3945,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1777 107),(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4023,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),Z2652⟩,⟨⟨(R u1 Z798 1),Z3644,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1466,(R Z4115 u106 106),Z1466,Z1466⟩,(R u44 Z2128 44),Z2771⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2911,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z3881,Z985,Z985⟩,Z1633,Z2384⟩,⟨⟨(R Z469 u106 106),Z3305,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1146 71),Z3965,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,Z2551⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1324 27),Z4042,(R u27 Z1324 27),(R u27 Z1324 27)⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨Z845,Z3727,Z845,Z845⟩,⟨(R Z1502 u32 32),Z4143,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u44 Z2236 44),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3775,Z886,Z886⟩,Z1530,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,(R Z3913 u32 32),Z1032,Z1032⟩,(R u65 Z1682 65),Z2422⟩,⟨⟨Z558,Z3328,Z558,Z558⟩,⟨Z1202,(R Z3989 u32 32),Z1202,Z1202⟩,Z1879,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4081,Z1395,Z1395⟩,Z2039,Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3826,Z921,Z921⟩,Z1569,Z2329⟩,⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z3933,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1741 u106 106),Z2470⟩,⟨⟨(R Z601 u5 5),Z3382,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),Z4009,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z771,Z3608,Z771,Z771⟩,⟨Z1434,(R Z4100 u32 32),Z1434,Z1434⟩,(R u57 Z2083 57),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2898,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3863,Z973,Z973⟩,Z1621,Z2358⟩,⟨⟨Z425,Z3293,Z425,Z425⟩,⟨(R u7 Z1116 7),Z3951,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨(R Z632 u69 69),Z3434,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1297,Z4028,Z1297,Z1297⟩,Z1958,Z2656⟩,⟨⟨(R u1 Z806 1),Z3661,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1477 u125 125),(R Z4120 u106 106),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2142 u58 58),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3885,Z990,Z990⟩,Z1637,Z2392⟩,⟨⟨(R u27 Z477 27),Z3309,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),Z3971,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1339 27),Z4047,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨Z854,Z3735,Z854,Z854⟩,⟨Z1510,Z4147,Z1510,Z1510⟩,(R u44 Z2240 44),Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2815,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z3750,Z866,Z866⟩,⟨Z1516,Z4154,Z1516,Z1516⟩,(R u44 (R Z2247 u43 43) 44)⟩,⟨⟨(R u7 Z295 7),Z3052,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3900,Z995,Z995⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨(R u107 Z507 107),Z3314,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1167,Z3976,Z1167,Z1167⟩,Z1841,Z2570⟩,⟨⟨Z682,Z3519,Z682,Z682⟩,⟨(R (R u27 Z1348 27) u59 59),Z4054,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2005,Z2683⟩⟩,⟨⟨⟨Z35,(R u117 Z2846 117),Z35,Z35⟩,⟨Z896,Z3783,Z896,Z896⟩,(R u27 Z1545 27),Z2307⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3198,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,(R Z3918 u106 106),Z1041,Z1041⟩,Z1699,Z2435⟩,⟨⟨Z574,Z3339,Z574,Z574⟩,⟨Z1215,(R Z3994 u106 106),Z1215,Z1215⟩,Z1889,Z2607⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1416,Z4087,Z1416,Z1416⟩,Z2049,Z2699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2887,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3833,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1582 u91 91),Z2334⟩,⟨⟨(R u65 Z396 65),(R (R Z3237 u59 59) u61 61),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3938,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,(R Z2484 u108 108)⟩,⟨⟨Z612,Z3390,Z612,Z612⟩,⟨Z1269,Z4014,Z1269,Z1269⟩,(R u70 Z1935 70),(R Z2644 u123 123)⟩,⟨⟨Z781,Z3623,Z781,Z781⟩,⟨(R Z1454 u61 61),Z4106,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u121 Z2109 121),Z2753⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2903,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3874,Z978,Z978⟩,Z1626,Z2371⟩,⟨⟨Z440,Z3298,Z440,Z440⟩,⟨(R u7 Z1126 7),Z3956,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z4034,Z1312,Z1312⟩,(R u7 Z1971 7),Z2661⟩,⟨⟨(R u65 Z826 65),Z3690,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1486,Z4134,Z1486,Z1486⟩,(R (R (R u107 Z2217 107) u108 108) u123 123),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2833 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3757,Z873,Z873⟩,⟨Z1520,Z4162,Z1520,Z1520⟩,Z2278⟩,⟨⟨(R u71 Z301 71),(R (R Z3100 u122 122) u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3904,Z1001,Z1001⟩,(R u1 Z1659 1),(R u107 Z2414 107)⟩,⟨⟨Z529,Z3318,Z529,Z529⟩,⟨(R Z1187 u32 32),Z3980,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1848,Z2583⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1379 27),Z4059,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2023,Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2857,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3789,Z902,Z902⟩,Z1550,Z2320⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3924,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R u44 Z2440 44)⟩,⟨⟨(R Z578 u108 108),Z3353,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1225 57),Z4000,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,(R (R Z4091 u32 32) u106 106),Z1420,Z1420⟩,Z2060,(R u117 Z2733 117)⟩⟩,⟨⟨⟨Z162,Z2891,Z162,Z162⟩,⟨(R Z950 u91 91),Z3841,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1614,Z2341⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3942,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1771 u43 43),Z2488⟩,⟨⟨Z619,Z3412,Z619,Z619⟩,⟨Z1281,(R Z4019 u32 32),Z1281,Z1281⟩,(R u70 Z1944 70),Z2649⟩,⟨⟨Z789,Z3639,Z789,Z789⟩,⟨Z1460,Z4111,Z1460,Z1460⟩,Z2122,Z2767⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z3878,Z982,Z982⟩,Z1630,(R Z2380 u106 106)⟩,⟨⟨Z450,Z3302,Z450,Z450⟩,⟨(R u71 Z1139 71),Z3962,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1806,Z2541⟩,⟨⟨(R u6 Z651 6),Z3488,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1319 u122 122),Z4039,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1977 7),Z2665⟩,⟨⟨(R u65 Z835 65),Z3710,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1491,Z4139,Z1491,Z1491⟩,(R (R u107 Z2222 107) u123 123),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3763,Z880,Z880⟩,⟨Z1526,Z4166,Z1526,Z1526⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),(R (R Z3104 u108 108) u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3908,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1675 65),(R u107 Z2419 107)⟩,⟨⟨Z554,Z3324,Z554,Z554⟩,⟨Z1196,Z3984,Z1196,Z1196⟩,Z1852,Z2590⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,(R Z4077 u32 32),Z1389,Z1389⟩,Z2034,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2871,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3823,Z911,Z911⟩,Z1562,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),(R (R Z3209 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z3928,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1722,Z2463⟩,⟨⟨Z590,Z3376,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4004,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2623⟩,⟨⟨(R Z763 u32 32),Z3599,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1426 u91 91),(R Z4096 u32 32),(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2072 57),(R u117 Z2742 117)⟩⟩,⟨⟨⟨Z188,Z2895,Z188,Z188⟩,⟨Z955,Z3860,Z955,Z955⟩,Z1618,Z2348⟩,⟨⟨Z417,(R (R Z3263 u123 123) u125 125),Z417,Z417⟩,⟨(R u70 Z1103 70),Z3946,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3424,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4024,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1950 70),Z2653⟩,⟨⟨(R u1 Z800 1),Z3645,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1468,(R Z4116 u106 106),Z1468,Z1468⟩,(R u44 Z2130 44),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3882,Z986,Z986⟩,Z1634,Z2385⟩,⟨⟨(R Z472 u106 106),Z3306,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1148 71),Z3966,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1822,Z2553⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1327 27),Z4044,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨Z847,Z3729,Z847,Z847⟩,⟨(R Z1505 u32 32),Z4144,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u44 Z2237 44),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3776,Z889,Z889⟩,Z1531,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),(R Z3914 u32 32),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1684 65),Z2424⟩,⟨⟨Z559,Z3331,Z559,Z559⟩,⟨Z1204,(R Z3990 u32 32),Z1204,Z1204⟩,(R u117 Z1881 117),Z2594⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1412,Z4082,Z1412,Z1412⟩,Z2042,Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2883 u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3827,Z925,Z925⟩,Z1570,Z2330⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z3934,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1742,Z2471⟩,⟨⟨(R Z602 u5 5),Z3384,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),Z4010,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨Z772,Z3610,Z772,Z772⟩,⟨(R Z1450 u61 61),(R Z4101 u32 32),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 (R u107 Z2102 107) 121),(R u117 Z2749 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2899,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z3864,Z974,Z974⟩,Z1622,Z2359⟩,⟨⟨Z428,Z3294,Z428,Z428⟩,⟨(R u7 Z1118 7),Z3952,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1786 107),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨Z1300,Z4029,Z1300,Z1300⟩,(R u7 Z1962 7),Z2657⟩,⟨⟨(R u1 Z811 1),Z3663,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1478 u125 125),(R Z4121 u106 106),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u107 Z2207 107),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2942 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z3886,Z991,Z991⟩,Z1638,Z2396⟩,⟨⟨(R u27 Z480 27),Z3310,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z3972,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3510,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4049,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2000 71),Z2679⟩,⟨⟨Z856,Z3737,Z856,Z856⟩,⟨Z1511,Z4149,Z1511,Z1511⟩,(R u44 Z2241 44),Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z868,Z3752,Z868,Z868⟩,⟨Z1517,Z4155,Z1517,Z1517⟩,(R u44 (R Z2248 u43 43) 44)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z996,Z3901,Z996,Z996⟩,(R u1 Z1649 1),Z2411⟩,⟨⟨(R u107 Z513 107),Z3315,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1170,Z3977,Z1170,Z1170⟩,Z1844,Z2571⟩,⟨⟨Z686,Z3521,Z686,Z686⟩,⟨Z1375,Z4055,Z1375,Z1375⟩,Z2011,Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2847 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3784,Z897,Z897⟩,(R u27 Z1546 27),Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3199,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1043 117),Z3921,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1701,(R u44 Z2436 44)⟩,⟨⟨(R Z575 u108 108),Z3341,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1216,Z3997,Z1216,Z1216⟩,(R u117 Z1890 117),Z2610⟩,⟨⟨(R u71 Z727 71),Z3577,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4088,Z1417,Z1417⟩,Z2051,(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2888,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3835,Z947,Z947⟩,(R Z1583 u91 91),Z2335⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3939,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2485⟩,⟨⟨Z613,Z3407,Z613,Z613⟩,⟨Z1274,Z4015,Z1274,Z1274⟩,(R u70 Z1938 70),(R Z2646 u123 123)⟩,⟨⟨Z784,Z3632,Z784,Z784⟩,⟨Z1456,Z4107,Z1456,Z1456⟩,(R u44 Z2118 44),Z2764⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2904,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3875,Z979,Z979⟩,Z1627,(R Z2376 u106 106)⟩,⟨⟨Z442,Z3299,Z442,Z442⟩,⟨(R u7 Z1127 7),(R Z3957 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u44 Z1801 44),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3470,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1316,(R Z4035 u32 32),Z1316,Z1316⟩,(R u7 Z1973 7),Z2662⟩,⟨⟨(R u65 Z828 65),Z3696,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1487,Z4136,Z1487,Z1487⟩,(R (R (R u107 Z2219 107) u108 108) u123 123),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2834 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3758,Z875,Z875⟩,⟨Z1522,Z4163,Z1522,Z1522⟩,Z2280⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3905,Z1002,Z1002⟩,Z1661,(R u107 Z2415 107)⟩,⟨⟨(R u44 Z531 44),Z3319,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1189 u32 32),Z3981,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1849 u108 108),Z2586⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1383 27),Z4060,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2025,Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z903 27),Z3792,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1552 27),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z3925,Z1057,Z1057⟩,Z1715,(R u44 Z2442 44)⟩,⟨⟨(R Z579 u108 108),Z3372,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1226 57),Z4001,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,(R Z2619 u59 59)⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,⟨Z1421,(R Z4093 u32 32),Z1421,Z1421⟩,Z2061,(R u117 Z2736 117)⟩⟩,⟨⟨⟨Z163,Z2892,Z163,Z163⟩,⟨Z951,Z3854,Z951,Z951⟩,Z1615,Z2343⟩,⟨⟨(R u65 Z408 65),(R (R Z3259 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z3943,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1774 107),(R u57 Z2490 57)⟩,⟨⟨Z622,Z3413,Z622,Z622⟩,⟨Z1283,Z4020,Z1283,Z1283⟩,(R u70 Z1946 70),Z2650⟩,⟨⟨Z792,Z3641,Z792,Z792⟩,⟨Z1462,Z4112,Z1462,Z1462⟩,Z2124,Z2768⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2909,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z983,Z3879,Z983,Z983⟩,Z1631,(R Z2381 u106 106)⟩,⟨⟨Z453,Z3303,Z453,Z453⟩,⟨(R u71 Z1142 71),Z3963,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1808 44),Z2547⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1320 u122 122),Z4040,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1978 7),Z2666⟩,⟨⟨(R u65 Z837 65),Z3713,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1499,Z4140,Z1499,Z1499⟩,(R u44 Z2234 44),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3767,Z882,Z882⟩,⟨Z1528,Z4167,Z1528,Z1528⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3158,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3911,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1676 65),(R u107 Z2420 107)⟩,⟨⟨Z555,Z3325,Z555,Z555⟩,⟨Z1198,Z3987,Z1198,Z1198⟩,(R (R Z1875 u5 5) u53 53),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3564,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,Z4078,Z1390,Z1390⟩,Z2035,Z2692⟩⟩,⟨⟨⟨Z88,(R Z2880 u64 64),Z88,Z88⟩,⟨(R u27 Z913 27),Z3824,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1563,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z3210 u122 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3931,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2464⟩,⟨⟨Z596,Z3378,Z596,Z596⟩,⟨(R u57 Z1235 57),Z4007,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2626⟩,⟨⟨Z768,Z3602,Z768,Z768⟩,⟨Z1428,(R Z4098 u32 32),Z1428,Z1428⟩,(R u57 Z2074 57),(R u117 Z2745 117)⟩⟩,⟨⟨⟨Z189,Z2896,Z189,Z189⟩,⟨Z956,Z3861,Z956,Z956⟩,Z1619,Z2351⟩,⟨⟨Z421,Z3291,Z421,Z421⟩,⟨Z1105,Z3947,Z1105,Z1105⟩,(R u107 Z1780 107),(R u57 Z2503 57)⟩,⟨⟨(R Z630 u69 69),Z3425,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1294 u58 58),Z4025,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1951 70),Z2654⟩,⟨⟨(R u1 Z802 1),Z3651,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1471,(R Z4117 u106 106),Z1471,Z1471⟩,(R u44 Z2132 44),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z3883,Z987,Z987⟩,Z1635,Z2386⟩,⟨⟨(R Z473 u106 106),Z3307,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1150 71),Z3967,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2557⟩,⟨⟨(R u70 Z668 70),Z3505,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1328 27),Z4045,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨Z849,Z3732,Z849,Z849⟩,⟨Z1508,Z4145,Z1508,Z1508⟩,(R u44 Z2238 44),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2843 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3778,Z892,Z892⟩,Z1532,Z2303⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3915,Z1035,Z1035⟩,Z1687,(R u107 Z2425 107)⟩,⟨⟨Z561,Z3333,Z561,Z561⟩,⟨Z1207,Z3991,Z1207,Z1207⟩,Z1883,Z2595⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z4083,Z1413,Z1413⟩,Z2043,Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2884 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3828,Z928,Z928⟩,Z1575,Z2331⟩,⟨⟨(R u1 Z385 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3935,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1743 u106 106),Z2476⟩,⟨⟨Z607,Z3385,Z607,Z607⟩,⟨(R u121 Z1260 121),Z4011,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),(R Z2641 u123 123)⟩,⟨⟨Z775,Z3611,Z775,Z775⟩,⟨(R Z1451 u61 61),(R Z4102 u106 106),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 (R u107 Z2104 107) 121),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2900,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3866,Z975,Z975⟩,Z1623,Z2363⟩,⟨⟨Z431,Z3295,Z431,Z431⟩,⟨(R u7 Z1120 7),(R Z3953 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1789 107),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1301,Z4030,Z1301,Z1301⟩,(R u7 Z1965 7),Z2658⟩,⟨⟨Z814,Z3665,Z814,Z814⟩,⟨(R Z1479 u125 125),(R Z4122 u106 106),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u107 Z2209 107),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2943 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z3896,Z992,Z992⟩,Z1639,Z2398⟩,⟨⟨(R Z496 u43 43),Z3311,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1156 71),Z3973,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4050 u32 32),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z2002 71),Z2680⟩,⟨⟨Z858,Z3739,Z858,Z858⟩,⟨Z1512,Z4150,Z1512,Z1512⟩,(R u44 Z2242 44),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2824,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z870,Z3754,Z870,Z870⟩,⟨Z1518,Z4156,Z1518,Z1518⟩,Z2276⟩,⟨⟨(R u7 Z297 7),Z3096,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3902,Z998,Z998⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨(R Z521 u91 91),Z3316,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1176,Z3978,Z1176,Z1176⟩,(R Z1846 u108 108),Z2579⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1377 27),Z4056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2017,Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2849,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3786,Z898,Z898⟩,(R u27 Z1547 27),Z2313⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3200,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1045 117),Z3922,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1705,Z2437⟩,⟨⟨(R Z576 u108 108),Z3351,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3998,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u117 Z1892 117),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3579,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,Z4089,Z1418,Z1418⟩,Z2054,(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z141,Z2889,Z141,Z141⟩,⟨(R Z948 u91 91),Z3837,(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1585 u91 91),Z2337⟩,⟨⟨(R u65 Z402 65),Z3247,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z3940,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,(R Z2486 u108 108)⟩,⟨⟨Z616,Z3408,Z616,Z616⟩,⟨Z1277,Z4016,Z1277,Z1277⟩,(R u70 Z1940 70),Z2647⟩,⟨⟨Z786,Z3633,Z786,Z786⟩,⟨Z1457,Z4109,Z1457,Z1457⟩,(R u44 Z2119 44),Z2765⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3876,Z980,Z980⟩,Z1628,(R Z2377 u106 106)⟩,⟨⟨Z443,Z3300,Z443,Z443⟩,⟨(R u7 Z1129 7),(R Z3958 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1803,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u6 Z648 6),Z3472,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1317 u122 122),Z4036,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1974 7),Z2663⟩,⟨⟨(R u65 Z830 65),Z3707,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1488,Z4137,Z1488,Z1488⟩,(R (R (R u107 Z2220 107) u108 108) u123 123),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2835 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3759,Z876,Z876⟩,⟨Z1523,Z4164,Z1523,Z1523⟩,Z2283⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3906,Z1003,Z1003⟩,(R u65 Z1670 65),Z2416⟩,⟨⟨(R u44 Z537 44),Z3320,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1191,Z3982,Z1191,Z1191⟩,(R Z1850 u108 108),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3547,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1384 27),Z4061,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2028,Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3816,Z905,Z905⟩,(R u27 Z1553 27),Z2324⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z3926,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R u44 Z2448 44)⟩,⟨⟨Z580,Z3373,Z580,Z580⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4002,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3596,Z739,Z739⟩,⟨(R Z1422 u91 91),(R Z4094 u32 32),(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2064,(R u117 Z2738 117)⟩⟩,⟨⟨⟨Z164,Z2893,Z164,Z164⟩,⟨Z952,Z3858,Z952,Z952⟩,Z1616,Z2345⟩,⟨⟨(R u65 Z411 65),(R (R Z3260 u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z3944,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,(R u57 Z2496 57)⟩,⟨⟨Z625,Z3415,Z625,Z625⟩,⟨(R Z1291 u58 58),(R Z4021 u106 106),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1947 70),Z2651⟩,⟨⟨(R u1 Z795 1),Z3642,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1465,(R Z4114 u106 106),Z1465,Z1465⟩,Z2126,Z2770⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2910,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z3880,Z984,Z984⟩,Z1632,Z2382⟩,⟨⟨Z459,Z3304,Z459,Z459⟩,⟨(R u71 Z1144 71),Z3964,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u44 Z1810 44),Z2548⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4041,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2667⟩,⟨⟨Z840,Z3725,Z840,Z840⟩,⟨Z1500,Z4141,Z1500,Z1500⟩,(R u44 Z2235 44),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3773,Z884,Z884⟩,Z1529,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,Z3912,Z1031,Z1031⟩,(R u65 Z1679 65),(R u107 Z2421 107)⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨Z1200,Z3988,Z1200,Z1200⟩,(R (R Z1876 u5 5) u53 53),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3566,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1391,(R Z4079 u106 106),Z1391,Z1391⟩,Z2038,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2881 u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3825,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1564,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z3932,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,Z2469⟩,⟨⟨Z599,Z3380,Z599,Z599⟩,⟨(R u121 Z1249 121),Z4008,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2627⟩,⟨⟨Z769,Z3603,Z769,Z769⟩,⟨Z1431,(R Z4099 u32 32),Z1431,Z1431⟩,(R u57 Z2081 57),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨Z190,Z2897,Z190,Z190⟩,⟨Z972,Z3862,Z972,Z972⟩,Z1620,Z2357⟩,⟨⟨Z424,Z3292,Z424,Z424⟩,⟨Z1110,Z3948,Z1110,Z1110⟩,(R u107 Z1783 107),(R Z2511 u53 53)⟩,⟨⟨(R Z631 u69 69),Z3427,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1295 u58 58),Z4026,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1952,Z2655⟩,⟨⟨(R u1 Z804 1),Z3654,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1476 u125 125),(R Z4119 u106 106),(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2135,(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2928 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,Z3884,Z989,Z989⟩,Z1636,Z2390⟩,⟨⟨Z474,Z3308,Z474,Z474⟩,⟨(R u71 Z1152 71),Z3968,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3508,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1333 27),Z4046,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨Z852,Z3733,Z852,Z852⟩,⟨Z1509,Z4146,Z1509,Z1509⟩,(R u44 Z2239 44),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2844 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3780,Z894,Z894⟩,Z1533,Z2304⟩,⟨⟨Z315,(R (R Z3182 u61 61) u64 64),Z315,Z315⟩,⟨(R u117 Z1037 117),Z3916,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1693,(R u107 Z2427 107)⟩,⟨⟨Z564,Z3335,Z564,Z564⟩,⟨Z1210,Z3992,Z1210,Z1210⟩,(R u117 Z1884 117),Z2601⟩,⟨⟨(R u71 Z721 71),Z3572,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4084,Z1414,Z1414⟩,Z2045,Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3829,Z931,Z931⟩,Z1576,Z2332⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z3936,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1744 u106 106),(R Z2482 u108 108)⟩,⟨⟨Z609,Z3386,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4012,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),(R Z2642 u123 123)⟩,⟨⟨Z777,Z3613,Z777,Z777⟩,⟨(R Z1452 u61 61),Z4104,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u121 (R u107 Z2106 107) 121),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2901,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3868,Z976,Z976⟩,Z1624,Z2365⟩,⟨⟨Z433,Z3296,Z433,Z433⟩,⟨(R u7 Z1122 7),(R Z3954 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3445,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1303,Z4031,Z1303,Z1303⟩,(R u7 Z1967 7),Z2659⟩,⟨⟨(R u65 Z821 65),Z3670,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1480 u125 125),Z4132,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u107 Z2211 107),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z2944 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z993,Z3897,Z993,Z993⟩,Z1640,(R Z2404 u43 43)⟩,⟨⟨Z501,Z3312,Z501,Z501⟩,⟨Z1158,Z3974,Z1158,Z1158⟩,Z1835,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3515,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4051,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z2003 71),Z2681⟩,⟨⟨Z860,Z3743,Z860,Z860⟩,⟨Z1513,Z4151,Z1513,Z1513⟩,(R u44 Z2243 44),Z2813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470951 ok2470951)
