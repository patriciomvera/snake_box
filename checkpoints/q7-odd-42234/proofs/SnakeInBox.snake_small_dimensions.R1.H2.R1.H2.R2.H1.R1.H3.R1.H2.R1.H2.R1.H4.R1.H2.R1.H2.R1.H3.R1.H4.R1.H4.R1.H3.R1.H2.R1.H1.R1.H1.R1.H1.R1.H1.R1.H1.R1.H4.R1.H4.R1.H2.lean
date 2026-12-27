import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2475506 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7382630448) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 117659824472116) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 14564384919)) (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (node (lf 252227970163572744) (lf 128658296356966) (lf 252227970163572744) (lf 252227970163572744)) (lf 1450145) (lf 139103053717661)) (node (node (lf 47832446984211) (lf 1105925) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 8486466157489704943750) (lf 128108474179749)) (node (node (lf 981886983818403986) (lf 16643981319) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465954168998) (lf 6376005711) (lf 8389501035))) (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 16980091037) (lf 1117012018962530504)) (node (node (lf 401425) (lf 3162407) (lf 401425) (lf 401425)) (lf 58827831877675) (lf 46734143692867) (lf 52232909938767)) (node (node (lf 7896026202252887867526) (lf 13422362629) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 797232803100295312) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 14832345243) (lf 14228267092) (lf 14832345243) (lf 14832345243)) (lf 11511025036863824265240) (lf 16040714439) (lf 139104127639781))) (node (node (node (lf 581639) (lf 2089209) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 125357748158536) (lf 30239321546787) (lf 30239321546787)) (lf 12819325111) (lf 14832853195)) (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (lf 3288703019) (lf 125908377182403) (lf 1144036915530088606)) (node (node (lf 119307280507017) (lf 16912449541) (lf 119307280507017) (lf 119307280507017)) (lf 33538930286629) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 4228112407) (lf 17046839422) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 1761493) (lf 7449960495))) (node (node (node (lf 630813) (lf 3178765) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 126458199326806) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 68725718605901)) (node (node (lf 99516339626131) (lf 3293515) (lf 99516339626131) (lf 99516339626131)) (lf 12684992677) (lf 56630687883331) (lf 6913024067)) (node (node (lf 32437539397651) (lf 12482723847) (lf 32437539397651) (lf 32437539397651)) (lf 101167217803412) (lf 7315497029) (lf 495455339820105802)) (node (node (lf 2214846493) (lf 100066832859176) (lf 2214846493) (lf 2214846493)) (lf 279255615845777434) (lf 50583239688212) (lf 140203773485263)))) (node (node (node (node (lf 548871) (lf 2039929) (lf 548871) (lf 548871)) (node (lf 93469629776035) (lf 128654940913716) (lf 93469629776035) (lf 93469629776035)) (lf 12685107373) (lf 122609976533143)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 136355146301546) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 1135028616763637916)) (node (node (lf 84023517546408279781031942) (lf 1089553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452267) (lf 43985364631620) (lf 127558718357668)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 104465886920854) (lf 7449731147) (lf 59930565189709))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 116560715481146) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 1117012018828214424)) (node (node (lf 1450129) (lf 3162411) (lf 1450129) (lf 1450129)) (lf 129204361732267) (lf 55531042021443) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 14362001413) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 5436465229) (lf 139104127639725))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 138551887888456) (lf 56628540153895) (lf 56628540153895)) (lf 12819292335) (lf 14967070875)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (lf 3288703013) (lf 125908377247941) (lf 6376103969)) (node (node (lf 101715094446217) (lf 139271) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524986916) (lf 129207314800843) (lf 1049465172316979368)) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 1794263) (lf 8523735119))) (node (node (node (lf 1417361) (lf 3293453) (lf 1417361) (lf 1417361)) (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 1564861) (lf 6241820701)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 98531217821735768159698950) (lf 106993846205060452603936802)) (node (node (lf 10404224882845128286226) (lf 14227767303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638441930791) (lf 14832738507) (lf 495454789460115498)) (node (node (lf 10805829789) (lf 117659019165736) (lf 10805829789) (lf 10805829789)) (lf 104466222637226) (lf 14832803989) (lf 1144045712696983758)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904768684216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 102266795671606) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665309) (lf 119311441764505)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 139654620758136) (lf 128104984289417) (lf 128104984289417)) (lf 6644392003) (lf 6376087631)) (node (node (lf 100615985504407) (lf 11274616837) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 119310502125765) (lf 61029808365639)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 14027448523) (lf 8389501029))) (node (node (node (lf 1122437) (lf 8523595838) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 126456320278586) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 423388948615217178)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (lf 102816082649251) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 252219172996694036) (lf 15301640197) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959840803) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 1302559) (lf 15436226662) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 5436448841) (lf 1135037413930598572))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 125358553464916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17114325151) (lf 1810525)) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (lf 7315234853) (lf 8412670172895966150788) (lf 51683221176352)) (node (node (lf 6789122479188201341064) (lf 10200743943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524872212) (lf 1679437) (lf 61030211084387)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 34638710399003) (lf 1794195) (lf 69826438324303))) (node (node (node (lf 1679493) (lf 3244303) (lf 1679493) (lf 1679493)) (node (lf 8486322024707362447494) (lf 136354072559706) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12685090993) (lf 68725718556701)) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449485359) (lf 118211393167559) (lf 55531981545509)) (node (node (lf 102814874558611) (lf 14630469639) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 15906513101) (lf 131407411765419)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 990910679573102740) (lf 1144045712428351662)))) (node (node (node (node (lf 1204359) (lf 8389492796) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 119858981978166) (lf 55528894308389) (lf 55528894308389)) (lf 12685058221) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118005452542083208) (lf 13624729795) (lf 8523604055)) (node (node (lf 118209782145171) (lf 12214255621) (lf 118209782145171) (lf 118209782145171)) (lf 11215841098488869093392) (lf 114912455614601) (lf 60480052543526)) (node (node (lf 6241624093) (lf 12482723857) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 13893198023) (lf 8389500973))) (node (node (node (lf 1105927) (lf 17114587327) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 139650460008506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732412989545260630046) (lf 51683154018330)) (node (node (lf 225194276496244755) (lf 3178813) (lf 225194276496244755) (lf 225194276496244755)) (lf 837765199746654370) (lf 112713432342723) (lf 140202699579599)) (node (node (lf 88520954929301) (lf 15704342533) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579221) (lf 58829979607107) (lf 136904835915945)) (node (node (lf 6375612447) (lf 16644186232) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 114912858317001) (lf 1957999))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 138552693194836) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 6241869853)) (node (node (lf 83417800140907063963435012) (lf 3162443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12684992683) (lf 56629748359235) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 12080021511) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 5436448837) (lf 59930565173291)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 6174711876) (lf 110621361574202983892762670))) (node (node (node (lf 918828892453732484) (lf 3178773) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 128658162139236) (lf 26940786647049) (lf 26940786647049)) (lf 1548465) (lf 121510733455517)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 127008023044291) (lf 55531914428452)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913847318) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 6644080675) (lf 100067638165556) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 6308945942) (lf 7315529777))))) (node (node (node (node (node (lf 548869) (lf 7248412720) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 14967038151)) (node (node (lf 647215) (lf 3211543) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 136354877866086) (lf 97318121824421) (lf 97318121824421)) (lf 855787295642878112) (lf 1135028616763703500)) (node (node (lf 47832447049751) (lf 1089543) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 1646665) (lf 129757943210180)) (node (node (lf 981886983952621714) (lf 16644104312) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954168982) (lf 7449747535) (lf 7315742797))) (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 977398781112287384)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (lf 10994520702001000833058) (lf 55530236715075) (lf 69825364451415)) (node (node (lf 7896026205551489900678) (lf 13422862408) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691421747) (lf 128106595131529) (lf 131407143297191)) (node (node (lf 10805813397) (lf 14362001425) (lf 10805813397) (lf 10805813397)) (lf 12416639157) (lf 16040845519) (lf 130307900350669))) (node (node (node (lf 1122439) (lf 2072825) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 126457259802696) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 14832853147)) (node (node (lf 1237139) (lf 3309887) (lf 1237139) (lf 1237139)) (lf 3020251173) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 119309428007063) (lf 16912523388) (lf 119309428007063) (lf 119309428007063)) (lf 33538930286613) (lf 129206375243971) (lf 136904835670185)) (node (node (lf 6375596055) (lf 92369177608216) (lf 6375596055) (lf 6375596055)) (lf 12416524441) (lf 1794261) (lf 8523735143))) (node (node (node (lf 630829) (lf 3195149) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 128657222615126) (lf 100617059360931) (lf 100617059360931)) (lf 12819341497) (lf 68725718605853)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (lf 15906218149) (lf 56630687948871) (lf 6913024035)) (node (node (lf 50031738724379) (lf 12483354682) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 7315628109) (lf 495455339820105770)) (node (node (lf 2214846489) (lf 102265856147496) (lf 2214846489) (lf 2214846489)) (lf 105016045559963) (lf 14564368581) (lf 140203773485231)))) (node (node (node (node (lf 286739) (lf 16712016089) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 12685107357) (lf 999917878962077846)) (node (node (lf 1695889) (lf 3195163) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 138554169589866) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 1135028616360984732)) (node (node (lf 87421443301523) (lf 1187973) (lf 87421443301523) (lf 87421443301523)) (lf 12819226791) (lf 40136872591368) (lf 129757741613220)) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 6375989319) (lf 59930565189677))) (node (node (node (lf 172037) (lf 69826438225983) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 117660227125306) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 1794139)) (node (node (lf 1712273) (lf 3195179) (lf 1712273) (lf 1712273)) (lf 102815948431523) (lf 46734412161093) (lf 69825364418639)) (node (node (lf 13745439023113) (lf 14362386518) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 8560226109437932765320) (lf 127558852591782)) (node (node (lf 14832345237) (lf 15301640209) (lf 14832345237) (lf 14832345237)) (lf 12416639145) (lf 5436465225) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 139651399532616) (lf 56628003266595) (lf 56628003266595)) (lf 12819292319) (lf 122610245001371)) (node (node (lf 46730922074131) (lf 3227973) (lf 46730922074131) (lf 46730922074131)) (lf 4094042157) (lf 7822338331541218279556) (lf 6241787937)) (node (node (lf 119307280490633) (lf 1187847) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986900) (lf 129207314768067) (lf 1117020816129196200)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 1761475) (lf 8523735087))) (node (node (node (lf 1679505) (lf 3326221) (lf 1679505) (lf 1679505)) (node (lf 6715398561535624495238) (lf 125358956118106) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564857) (lf 8389369933)) (node (node (lf 117110136348821) (lf 3228003) (lf 117110136348821) (lf 117110136348821)) (lf 3288719403) (lf 113812943986883) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 14228185172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930775) (lf 15906480331) (lf 131407546245323)) (node (node (lf 10805829785) (lf 119858042454056) (lf 10805829785) (lf 10805829785)) (lf 104466222637210) (lf 14295802005) (lf 1144045712696983726)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 109963377180726) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 136903762043081)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 8523604059)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 128106595147973) (lf 56631493189671)) (node (node (lf 6241394717) (lf 12080021521) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 14027448519) (lf 7315693645))) (node (node (node (lf 1220741) (lf 69826371108926) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 128655343566906) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 51683221266458)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (lf 129204361715875) (lf 97926090784102505085681668) (lf 122610245099679)) (node (node (lf 252215324504653832) (lf 15301910628) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840787) (lf 1663051) (lf 128108608659657)) (node (node (lf 2214846491) (lf 15704342545) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 5436448841) (lf 1067481769849749676))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309487) (lf 6241869909)) (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (lf 7315365933) (lf 8412670172896167501956) (lf 6308888608)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447589) (lf 5167996997) (lf 61030211084363)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 981902380739608722) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 3260687) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 138553095848026) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12685090977) (lf 105181121517887267174711324)) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945638) (lf 14832738501) (lf 130857723322570)) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 1761367) (lf 7449976913)))) (node (node (node (node (lf 1335431) (lf 8389361724) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (lf 12685058205) (lf 119311307448473)) (node (node (lf 1187857) (lf 3195173) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 1630403) (lf 6376054815)) (node (node (lf 118209782210711) (lf 12214902838) (lf 118209782210711) (lf 118209782210711)) (lf 11879702701) (lf 128107668906183) (lf 56631426072614)) (node (node (lf 10805813403) (lf 12483436602) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 14966972619) (lf 68726792429645))) (node (node (node (lf 73735) (lf 140203706269886) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 116561655005256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732696719070832541726) (lf 14967087323)) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (lf 1053937981860438178) (lf 117111478853827) (lf 140202699579551)) (node (node (lf 84122774184073) (lf 15704563818) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834789) (lf 12175256455500821782594) (lf 128108608430249)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 114912791199888) (lf 7449960551))) (node (node (node (lf 7379454313395251101828) (lf 3178761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 139652204838996) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 51133398294605)) (node (node (lf 83418980732527781374738436) (lf 3195211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15906218155) (lf 47834058006599) (lf 6778806339)) (node (node (lf 7969822190145161560200) (lf 12080701492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 6241787981) (lf 61030076801099)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 6174711828) (lf 140203773485287))) (node (node (node (lf 253959) (lf 3195157) (lf 253959) (lf 253959)) (node (lf 252227970163589156) (lf 136354743648356) (lf 252227970163589156) (lf 252227970163589156)) (lf 1548449) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 7449468967) (lf 127008023109831) (lf 59380406452260)) (node (node (lf 120409073868947) (lf 15436144742) (lf 120409073868947) (lf 120409073868947)) (lf 279253416822489110) (lf 1695823) (lf 130857655943338)) (node (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 5839044630) (lf 7382859856))))) (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 14967038103)) (node (node (lf 9961593105864873607174) (lf 3227927) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402149) (lf 138553901154406) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 995415378645057692)) (node (node (lf 84022336846697872777953286) (lf 1106053) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11745452199) (lf 44535120453701) (lf 129757943210148)) (node (node (lf 1286173) (lf 16912449543) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 5302214727) (lf 7315742765))) (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 139650191573046) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 1117012018962530456)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (lf 10994736874783114616866) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 7896026205551422750854) (lf 14227767301) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 128107668971721) (lf 130857454854342)) (node (node (lf 12684894365) (lf 14362484822) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 8781650092566125297862) (lf 130307900350637))) (node (node (node (lf 1237127) (lf 17047716088) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 128656283091016) (lf 30239724216359) (lf 30239724216359)) (lf 12819325087) (lf 121510733373595)) (node (node (lf 1269907) (lf 3350935) (lf 1269907) (lf 1269907)) (lf 4094009387) (lf 125907840344261) (lf 1144036915261587614)) (node (node (lf 88520954912905) (lf 17046683653) (lf 88520954912905) (lf 88520954912905)) (lf 31339638464533) (lf 129207314784459) (lf 1117020816129425608)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (lf 16711622825) (lf 1745091) (lf 7449927759))) (node (node (node (lf 9887797121271134814212) (lf 3244301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 136353804124246) (lf 127005338427555) (lf 127005338427555)) (lf 12819341489) (lf 6241820749)) (node (node (lf 99516339658901) (lf 3178845) (lf 99516339658901) (lf 99516339658901)) (lf 15906349229) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 50031738740763) (lf 13422362631) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 14027432139) (lf 495455339819909162)) (node (node (lf 2214830105) (lf 109962437656616) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 14564368533) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 16712016057) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 16980091067) (lf 119311441764553)) (node (node (lf 1302663) (lf 3244315) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 139653681234026) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 1826911)) (node (node (lf 100615582834835) (lf 10200743941) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 43985364631560) (lf 1062977070777794724)) (node (node (lf 6241361947) (lf 10201735192) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 7449731143) (lf 68726792478797))) (node (node (node (lf 303109) (lf 8523726942) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 119859250413626) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 52233044189259)) (node (node (lf 1204243) (lf 3244331) (lf 1204243) (lf 1204243)) (lf 129204227498147) (lf 55530505183301) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 14630469637) (lf 18143619768329) (lf 18143619768329)) (lf 3691405347) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 15302008932) (lf 14832607389) (lf 14832607389)) (lf 12416639129) (lf 5436465225) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 117661971955796) (lf 56628540137507) (lf 56628540137507)) (lf 17114325175) (lf 14698504347)) (node (node (lf 46731190509587) (lf 3293509) (lf 46731190509587) (lf 46731190509587)) (lf 7315267629) (lf 8412634141899923931268) (lf 6308986960)) (node (node (lf 119309428007061) (lf 1105937) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 981897982156300482) (lf 1117020815994978472)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 1761427) (lf 69826438324327))) (node (node (node (lf 1286277) (lf 3162383) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 126458467762266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564849) (lf 8389369885)) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 118210990497987) (lf 59930162520133)) (node (node (lf 102815008792731) (lf 14362001415) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680295) (lf 14027432133) (lf 131407546245291)) (node (node (lf 10805813401) (lf 125355600674856) (lf 10805813401) (lf 10805813401)) (lf 855787295844155546) (lf 121510599237781) (lf 1076488969238724782)))) (node (node (node (node (lf 1335429) (lf 68726792364093) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 116560447045686) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 119311441666201)) (node (node (lf 1695903) (lf 3244321) (lf 1695903) (lf 1695903)) (lf 8560118009301034123428) (lf 13624713411) (lf 6376087583)) (node (node (lf 118209782161559) (lf 12080021509) (lf 118209782161559) (lf 118209782161559)) (lf 3288719401) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 4093878293) (lf 12080783412) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 14966989007) (lf 7315693613))) (node (node (node (lf 1351813) (lf 17114718431) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 136351925076026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 423388948615217178)) (node (node (lf 1812127763) (lf 3309873) (lf 1812127763) (lf 1812127763)) (lf 129205167055019) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 252219172996694024) (lf 15435874309) (lf 252219172996694024) (lf 252219172996694024)) (lf 1482805) (lf 58829979623499) (lf 128108608659625)) (node (node (lf 2214846487) (lf 15704662122) (lf 2214846487) (lf 2214846487)) (lf 136901614297241) (lf 663629) (lf 1135037413930401964))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811120685952352403462) (lf 128657088397396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309471) (lf 6241869901)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (lf 11879686315) (lf 1630279) (lf 6174670880)) (node (node (lf 7969822190145161576596) (lf 11274616839) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 6241755211) (lf 61030211084331)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 1744981) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 3293455) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 139652607492186) (lf 1384489) (lf 1384489)) (lf 1548473) (lf 121510733455565)) (node (node (lf 30238247673875) (lf 3285391) (lf 30238247673875) (lf 30238247673875)) (lf 4228243499) (lf 127008023060679) (lf 59380406698052)) (node (node (lf 102815008776339) (lf 15301640199) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913945622) (lf 15906480325) (lf 130857723322538)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 52232641372183) (lf 7449976881)))) (node (node (node (node (lf 1597575) (lf 68726725247036) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 126456051843126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091061) (lf 136903762026649)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (lf 8560118009301034107016) (lf 1663171) (lf 8523604047)) (node (node (lf 6715326495144419672198) (lf 12482723845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879702697) (lf 119310502125705) (lf 60480052314150)) (node (node (lf 10537361557) (lf 13422960712) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 16040714443) (lf 68726792429613))) (node (node (node (lf 188423) (lf 17114833145) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 122610379350219)) (node (node (lf 10403094675) (lf 3309885) (lf 10403094675) (lf 10403094675)) (lf 1053944579064430763) (lf 125907571876035) (lf 1144036915530088654)) (node (node (lf 101715094462613) (lf 16643981317) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 114912791167120) (lf 8523735147))) (node (node (node (lf 368645) (lf 3211529) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 119861129461846) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (lf 11879686309) (lf 56630151028807) (lf 6778806307)) (node (node (lf 1269787) (lf 12214255623) (lf 1269787) (lf 1269787)) (lf 103366442524836) (lf 7315529805) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 5704810516) (lf 131407411994831))) (node (node (node (lf 385031) (lf 3227925) (lf 385031) (lf 385031)) (node (lf 252224121671548936) (lf 138553766936676) (lf 252224121671548936) (lf 252224121671548936)) (lf 1515697) (lf 139103053766813)) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 7896134315035445444742) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 15704342535) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107859607) (lf 5436465227) (lf 1941613)) (node (node (lf 3422871587) (lf 109963242962996) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 51682885550102) (lf 7382859824))))) (node (node (node (node (node (lf 286727) (lf 802866) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (lf 12685107381) (lf 14430036119)) (node (node (lf 1302673) (lf 3277079) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 139653412798566) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 1135028616763703452)) (node (node (lf 84023517438318590189256710) (lf 1187845) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226795) (lf 44535120437257) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 16912539772) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 6375989323) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 109963645616186) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 1117012018962432152)) (node (node (lf 1319057) (lf 3309863) (lf 1319057) (lf 1319057)) (lf 102816082665643) (lf 55530505150531) (lf 69825364451407)) (node (node (lf 1253401) (lf 14228168788) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 8560262142083443769540) (lf 130857454854310)) (node (node (lf 14832378013) (lf 14630469649) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 1712209) (lf 139104127639757))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 17114325179) (lf 14967070923)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (lf 7315234859) (lf 125908377215173) (lf 6376104017)) (node (node (lf 119307817394325) (lf 17046741118) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 129206509461699) (lf 1117020816129425576)) (node (node (lf 3468267126628559306774) (lf 100065759117336) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 16711622809) (lf 1745043) (lf 7449927727))) (node (node (node (lf 1286289) (lf 3260685) (lf 1286289) (lf 1286289)) (node (lf 127005875298467) (lf 138552827412566) (lf 127005875298467) (lf 127005875298467)) (lf 12819341473) (lf 8389369941)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488486564) (lf 98531217785703672605851654) (lf 7181459491)) (node (node (lf 50031738707987) (lf 13422878792) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 13758980293) (lf 486447590205374506)) (node (node (lf 10625473221738958618640) (lf 116559507521576) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 14832804037) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 16711884985) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 139650057355316) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 136903762043093)) (node (node (lf 1433735) (lf 3277083) (lf 1433735) (lf 1433735)) (node (lf 128104447385737) (lf 138555109113976) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 6376087639)) (node (node (lf 118207768879251) (lf 10201636888) (lf 118207768879251) (lf 118207768879251)) (lf 16040583343) (lf 43985364615176) (lf 1892455)) (node (node (lf 2214830101) (lf 11274616849) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 7449862223) (lf 68726792478765))) (node (node (node (lf 565253) (lf 8523726910) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 51683221266506)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 18143619751945) (lf 14630821978) (lf 18143619751945) (lf 18143619751945)) (lf 3691405331) (lf 8560262142083443769480) (lf 130857387475110)) (node (node (lf 8117414157133615939732) (lf 15435874321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622839) (lf 663631) (lf 1135037413930598604))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (lf 17114325167) (lf 999920078253801626)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (lf 4094009381) (lf 8412670170696942895236) (lf 6308986912)) (node (node (lf 119309428007049) (lf 1187975) (lf 119309428007049) (lf 119309428007049)) (lf 270245118056103956) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 34638710399019) (lf 1794243) (lf 61030076833839))) (node (node (node (lf 1417349) (lf 3211535) (lf 1417349) (lf 1417349)) (node (lf 8486322021408760414342) (lf 128657491050586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1564833) (lf 68725718556749)) (node (node (lf 7822122132367603810436) (lf 3342691) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228259887) (lf 127007083520195) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 14362402902) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 14832771277) (lf 130307900137643)) (node (node (lf 725166411895472272) (lf 126455112319016) (lf 725166411895472272) (lf 725166411895472272)) (lf 103366643761306) (lf 121510330671253) (lf 1144045712696787118)))) (node (node (node (node (lf 1597573) (lf 8389492828) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 117659958689846) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 136903762043033)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (lf 8560081976655523119240) (lf 1614019) (lf 6376054863)) (node (node (lf 100615985488019) (lf 12080685108) (lf 100615985488019) (lf 100615985488019)) (lf 3288703017) (lf 119311039013063) (lf 60480052543558)) (node (node (lf 6241361941) (lf 12215001142) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 16040730831) (lf 8389501005))) (node (node (node (lf 1613957) (lf 17114718399) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 138550948364346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 50583642390554)) (node (node (lf 3422740499) (lf 3211577) (lf 3422740499) (lf 3422740499)) (lf 129205167022243) (lf 97926681115943859833552900) (lf 140202699612319)) (node (node (lf 252219172996677640) (lf 15436128358) (lf 252219172996677640) (lf 252219172996677640)) (lf 31339638579237) (lf 58829979639883) (lf 136904835915977)) (node (node (lf 4228128799) (lf 16643981329) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 663625) (lf 1135037413527748780))) (node (node (node (lf 6198790635083801870468) (lf 3326211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 136353669906516) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 8389369947)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 11611234469) (lf 47833655337027) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 11275395112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 7315497035) (lf 59930565173323)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 34638576115755) (lf 51132995510293) (lf 69826438291503))) (node (node (node (lf 1679533) (lf 3326223) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 12685025441) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 3342703) (lf 47830433718291) (lf 47830433718291)) (lf 7449468971) (lf 127007486173379) (lf 59380406698020)) (node (node (lf 120407194820755) (lf 15301927012) (lf 120407194820755) (lf 120407194820755)) (lf 252231819058266134) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 3422855203) (lf 139649252048936) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 6308945990) (lf 7449747505)))) (node (node (node (node (lf 1335443) (lf 68726725247036) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 128655075131446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091053) (lf 136903761928345)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (lf 1400875) (lf 1613893) (lf 8523603999)) (node (node (lf 7895918115861830975622) (lf 12483338298) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11879686313) (lf 128107132035269) (lf 131407277777063)) (node (node (lf 12684861595) (lf 14227767313) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 14966972615) (lf 110016824868412175078228012))) (node (node (node (lf 319495) (lf 2089213) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 119860189937736) (lf 25841275035683) (lf 25841275035683)) (lf 11732696719070564040734) (lf 122610379350171)) (node (node (lf 1220755) (lf 3211583) (lf 1220755) (lf 1220755)) (lf 1417261) (lf 125907840311491) (lf 1004422578034032798)) (node (node (lf 119307280507029) (lf 16644087928) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 6375596059) (lf 17046683665) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 114912656949392) (lf 7449960527))) (node (node (node (lf 368669) (lf 3227913) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 51133398294557)) (node (node (lf 99516071190675) (lf 3260747) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 56630687899719) (lf 7181492323)) (node (node (lf 32437673631771) (lf 12214919222) (lf 32437673631771) (lf 32437673631771)) (lf 103366442524820) (lf 6241755205) (lf 58830516477995)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 270248416591036442) (lf 50583239688212) (lf 131407411994799))) (node (node (node (lf 647175) (lf 3277077) (lf 647175) (lf 647175)) (node (lf 252227970163589128) (lf 139653278580836) (lf 252227970163589128) (lf 252227970163589128)) (lf 1515681) (lf 139103053717709)) (node (node (lf 47830836371475) (lf 57349) (lf 47830836371475) (lf 47830836371475)) (lf 11879702699) (lf 8486466154191170060422) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 15704580202) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 5436465223) (lf 7315742821)) (node (node (lf 6644097059) (lf 116560312827956) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 14564384967) (lf 60480387940400))))))
set_option maxRecDepth 524288 in
private def p2475506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30141c58995043a0ef41d288991136227c4c689971092213442a8bf7108e2174466801100a612cc0658132980f16dc3fd4c0584ea252c48380a9014a026c38c87170ff61ff411e84870ab21414149838b180a213442588631192004403284b3065203341a581990bb53016176809b11660c62601c32306e93006194880697ff1da43b185570a752ff6068834a97f703542ee4bf9876e26525fbc94b120e026c07a80f915492fd639d872497e721840324bf1907e27025f7c0a9014e0e2c1c884830882265a5f6c781102d2fae06a85da97d312bc37a4be785ee0a8a5f2c82f08520fa255ac84915692f8e26f85f697c303541a548d991f623625efc4950ace13421bec20306fa0d825eec3ab04c20a6a59dc42116752f6e2b8856d0e052f66132872a97af0eac1c04bd58ae6132a5e7c57309a12f2e1cc804d026d2efe534860f14b52b1633e8ac4977b10741af4b7589e61c925abc25705312c2e12c8384952b2e545de838b16ea2c8448680f317962c844868bbf16ea17044948bbd071603cc54a8915072224645e7892116162d5a5e9c4f70e5e2f463dc882e979f2ef45ba8a95179e245254ac38b16422434480802715292f3e1c8891907162c8448680f300aa05642378382979b13c43054bcb92220e541cd8919122a2d14074846906bd2ef65e58bbd122a2d3448c80f316362e4448e4bcb977a24545a6891916420eb44864bc98efa1c0a5e3c23d0e5d2f16133838497871a3c3674bbd977a2c844868b51124a2efe30d8bbe978310bc5b84b0b805e00a45854bbf966a24825decbbd164224340798b51124a03a40aa847b06bd2ef659083b912192eee11e8384973f185c4084b75927a2e7c590890d16ea00bc014881117762ccc4904bbb8e7a1cdc59b4b9f96420f1c4864b758c3a2e5259fc1df02b12c860798b75127a2c8407e8919167e0e7448a8b4508522e7a21cc08508722ec643988f511812d0e11e871c967f2c8407e891901e62cfc4a2844d005a00a41c18389075608f45a14b3f97622cfc48a4bb98dbe2e0e26f8716964303cc5ba893d16422e0c48c839d167f2c6c48e8b9108820eac1c48911047a2cfa5c1cb75127a0e745a64b2197062464079891512522d14226894508522c844184881910223ec4484b858b022e125c1c91512522e0c4a0883f083a25144808027164220c44168429085e1ef448e8939175b0fa415b8a9a974f0c742414b5d805e00ac5ae4877880e0d7242cc08510b221da5bacba701fa24640798b7517592ede1fc83dc96eb0e2c016802b16ea24544218b911282247419283f9069d2ed62db86d296eb2d84214884116e92eb65d380fd01e62eb25d9c68f0c652ec65a28baf88522dc25d6c919108621041d78941128a2e4434c891d175e2eb448a4baf805a2c025d6c841128a2d145d5c42910612ea63ea882c974f24a44218b8312812c863498b20970700bc0158b82974b16dc34686d297470ea44084ba1898e1c0a5cfcb71128a2e762268b4497371f0c5ccc6d70e2d2e5e36b871a972b2d444924b938dae1f0c38c4b9188820e0a5c7c2610e4d2e3622b83ea971713d43924b89861602625c3c69d0da62e162c1882c970717045ae8924970300ac0148136911323ec4444b7f8e862cc25bec8310b1e20ba5bdc6b901312de6042816b10de222e47e888a96ef10341f54b7596e225125b9c79115f52dc634c883096df0e0c5b6c47507d52dae2fb858d10592da63e4882c96cf1a8c4184b6588260faa5b1c6df0e312d861d4838296bf1eb403c4b5d8cce17825adc60f10212d66234835c96af24d45aac26107092d4e12c8a9a96a300bc01585dc969f1cc44084b4d805a00ac5a5c32306992d262238aa8968f1a4c4184b4587460e0a5a1c27d12212d062268382967f00b4014827c967b1ee43934b3b883e01e259cc3a507092cde4988b2312692cd60178029166716dc2874b31877e2042597c7c3105d2cb61db8b2b880e2ca2591c6d716452ca6118835c964f1d04592c79112612c8e017802d0df12c862e4892c963f195c40d4b1d8dae1be2452c8f911492c6e1928b19805a00ac1a64b1789c617dc2c78716962b13d43954b13805a00a41404b1190e22c3e47c88d4961b1b7c4034b0b89be142a584c4c70e152c1e35084e30bed2c1626a871696070ea41c24b01864a0fe41a44aff8dc2201a57ec4af0df12bee36b86f695f31e5c3cc806495ef106403c4af585d60a8a579c8d911f6231a578c7090e0a15d42654ae78b422b9a577c7e70b420262576c2b70ef52bae36c877f0ec52ba612d87390e552b9e187809895cb08f41044ae3893e1762570c10302022a9256fc0c70bb52b76105870a95b7116c35d883a95b3031c1a64ad7959a20ea56ac4a90de92b4e07e837495a312bc2ec4acf84920dca566c6b70d6a0262565c84b00212b2638587030e7e08d2557c01104362aba563c5d10b9e0092562c67b00f12b0e20b8aaa95831dd43bd82e50ad601e255fc7e30fc2026255ec86f1577019455cc84d10c52ade3dd8718956b211c0084ab38a961de2558c011155f019442388fb10c12ab626a85f695571ea43d380789553101c1f54aa7885e20ba552c24d049e2a8e0088085109623f44374aa190de021254fc4950ee52a761d881589537172c2e680249533096c3954a9784c21caa54ac5c50b8e03a4012822306c1) (q (ReplayFast.packedGroup 6 0x29c430c8a3e99bb211c4de89ad0ca21e4440b89bc91ab111c41d4847935a33746678871198219dc4d085f30156029432885d9108e127c2578625133a14a426a85f70d322fc2423c9b1198221c433b89a10156029c05286510bb2127c25784a9133a176c06388d50d322704423852902a6135466f48d5824e252c04d85f70bf21b34367857f036a063c27388d511f222540f3484790e2211c3ed88210c821dca66eccc110e219dc4d085f3199e26b44a5809b120e194436b8cdd0c4a049c67185d90952176c38b8b170e3617ec2fb82fb15c202bc34d8ce5810a041443988f5110d338e26a88710cee333c66085f30ca2337431086250e1e268405580a7014a20fc4e086990bb217e424f80f30a56176c063815107861d1a670c325069133764d68cdd1341337e07985fa99bb1c3c2f980ab014a253c04585d9093e12bc4ce85290b9e140266dc457071133662578508999f210c6674cd786462b4a66ac787102d334e11e871a991b1b5c6464cd187e62072667c87100ce01ac2e1868a999b170c4d04c8f8852323a665c1910d9d332636f87cd18b1330666089a49977202442241438852265c05480a7085e266c2068483028632ea663c0d50bc1331636b8cc38f222fa2660c5c910e132fe1e18482997b10a44174cbb810e253c08e8cb781820faa63fc7bb136921c6033806b0d0a19444d48cb717e21a4c63f870f0b8226943498c571296026c41687cb0f921b3c41881b7010a21c447c88d50bee18bc24684e6997308641a64cb780ce01ac3444cb582a62632659c04d04f932c63988726995f1f0c6544cad89be32ae2db850899531a4c4164ca78e662e82652c68f18ad328e045806b004608142a68778994308c464fc7350e1132763bf8c3a9937007c01185d2908f26d43bf88471875326639a8702992f0dc438e4c9590e20212649c4df0bf53246042887311ea225c0f34c8f81e60dd2646c7910de9322e26a80f30bf932261fc881a990f0fcc40d4c858f22205a641c6d718313206074815a98ff31944d84c7d8882266a63dc3af102131e605380a5022a31de1da815898eb1eec36f871698e71fcc3664c7186460d22637c15d0c6531b610c8afa98d7127c2944c698ee6319e3dc882c98cb1f0c4164c638efa1bd2588cb110109318605580a518bf13d439b86130a5d3176309881098b703541a64c5984921c6262bc5b70d9931561da898c98a7029c052811518a30eb40ac45df818e177a627c0671216045408c80ee989b05644c64c4b84320d4258ec219163931260ac8c4781e617e2622c0fd0bf1310e3de882c98830fcc413486180ca14ec46c8860987f099c3974c3d84ce1caa61dc6d90ded30e63e68716986f1ef461ac699105930ce33385da986312bc5994c2f87520d72616c5b71005307626f871a982f02a4052826105253046206899a980b1f3438c4847936a1b6442389910432265460e8c110746101c60289969823211c4c88c1d0432265460883b91319304642389910432265410583631822211c4c88c1d043226544da80c7185a03f460b4c2d871604c42fc86990d92270441f8bed13793076423899104322654105835d07e6211c4c88219132a107460e89b4984b0ccc4034c11908e264410c8995134a30441dc89b51842268461289bd0f0e30ae3338816984b3084033890b184a02fc0774c298efa309e3288826984b211c4c88219132a082c611c41d06c530862e089a4983f1df44134c1d937a306e3c388189833092438d4c178746265a608c847132208644ca820b136a30444de87870b8226841ae83f3182b199c40e4c13818e1772608c847132208644ca820b083a0d723c4c6d90f1212c437a4c0f818e0d82606c32f100d30264a589070136032c0698ab0980b266c42ac32b100d211e10580a9014a21544d8884713721ce4407829c908f211c56589b497ef1ee43924acb8db222863bf86f4908f21544d8820b136a02a40528847132e09841d58292908f1bcc24f89b104ea2b2c4238bf7133a16dc4508802909723f44254bf78156029439d84f50a55228616486f30db2252c04d8be90b6e26843fd86110f7e1f044c680f910930214436884911620c62423c6f3136209d410586d91296241c05480a511422fdc14e873b133a2fa42db89a110061844164898d072e0ddc191884697ef0e2c5fb48a18de626c413a820b1296241c05480a5013608f40f9829705261cec1c5899d17d212b42db89a110061fec30882c905e2263412988a11092218444c8065043a03440f28130959720244d8820b01520294565823d052e0a4c39d83c30c4d2b2e4d2849f1012082c05480a7014a301407980fd131a2b2c1c58391053a05444ca873b01d21882565c9a50416127c60280fd131a03cc4048c0906e60f0c606484d909a12a45654abd957a0212606c4290152029c052829d02a21cec063862101d226541a58c0b87e6120a604c20b06560c8c4cd8995077a21da602c9a5180a26342fc868f135230241c583bd06ee0c8c4ca4c09815202944a7890b0526096c5634c05934a202405580a5024e189c39d852b09aa17ea5fcc0fd0bf5211e0fb832b065e087444c8849108e22a400884890ec22f9e5f3876697ef0ddc1918bf890ab26d436c877f0f7609d4105894b120e02a4052809b0dea1c6438b87fb0ffa08f40f984870ab214142bf82c90526) (ReplayFast.packedGroup 6 0x296c41386990ca21b3a468c3230e82204430f89cd01fa0e3c1bb823d0536012c09a472d8e5a294a148c29107e610344688a589a8b295c68f83491a8a082c11e829d06ee015456bc0fd139923466968a50852329446a38b53142a2b6424181df1aa2295c68b829d0536082c1488a5b047a077c2818275133e24944b48b9314a6097c56b89cd01fa0e5c09a837700a6201442d86f90bf217ec47d86ab090e23442734ad792d626840f580990d3213cc6218a550fba1c92148c96b134220fc52c82910f22294c37b825f0db2205c52a86570fb62b5c5274d5194a2351c4d08d631aa5351e6a383f3081a34b452c4d4796a6285456c874314ae1cec529848303be345c1488d3d9ac2296a148c48303be20fc1488a589a2f012c02a89cd01fa0e5c09a42918f222bec105896b13420a4c69e87b910761a343678657149e3544566412396a62b642f9896b024611e468b412396a628541488b2b13fe0c8c3a080f315b217cc4b58d4714ae0e441bb823d0536351402a84830396048a6a3c96b0be6204430f80c302410a46148847912d62b642f98b531a2f32dc6a38124852329441488ad90be6345c6b8896b16a62b642f98845081a120c65b81cb024935c65288b5312d6210c52c87911ac6048c0e58d2f0905358e30f88109abb0b5c1f44d1794a20a440798b53142a2b642f9896b108220fc52b8a590f22345c5298d5d0dee082c14a829d047a01544e68121072e03041bb8aa9064627fa6aec6d90bf229543468d298fb620ea68bcb5315b217cc528883f14b21e44148896b0e1e1b5c69480550242048c6b1801f1ab90a4656c85f30e76294c68b84790522358452d8b5312d620fc65b8a59024a1e440ec8d3d1adf1ee441d4d178e86295c39d8a530dae03cc5a98a1515b217cc1e5827512d6267c4b48d6f14b620fc52c87910dee082c43b89ff06460e441bb8375047a093c1498055024606c46b68d169adf1cec5298ad91ac31f0c61a4d298dae1bdc10580f31a7a0a4c3dc823d107607646944ad992d6249c5268ad914a613d439d8d5995322a6a689c23d06ed2b665268ad91ab2344a6adc24d0dc61c626acc74118ba26844938d6106260c7c23c8d5b14b61f0c3fe877d1ab221126adc47912d62684493883f1ab629643c08d6b975a29526b0c741165627fc5a98a150646317452b83911ad635bc62e89a11ac221126b7c74118ba295c5a98a15165627fc1c883231342249c41f8a591aa60fcc2058409069201e410584c510321c1e3be87069adb1f143e38bb1810a2ec421e4d6b8c2a01540ab8159018e12041a6820b053935a63e6882c9acf195c6b2c5c9149d358e52889a1052a082c37b879114b235862068d529abf0abc1f64d5d812609ca6adc313063a1ff43dc8b7b95b62dec41d4d59904e2b146abcca9149d355615b83e89aa70fac69b84829aa30c141f44d4f8b9205fa6a6c7431021352e05e83ea95b3293456c8d129a93218c44d8af9043e03441a64ad98e822d4c50a8b2b13fe0c8c0798ad9139a0e3c1bb823d1a8a25ac6a44ad9965627fc3a0861500aa204452b839106460ddc11e829b053212041058ad902b5352665b811d1a8f07441f54d4587e611e46a14d418f022952689ca511a2635026a1c34904160a526a0ca5b16a6285436b87c3172620bc69fc36d100d344e5a98a150dae2934281883f14b21e4437b820b1a761ee43fe871906260bb411e8d13052934ee69d883a9a7b1b5c37b87fd0e32082c189823d052534ee41f8a590d62293c69cc657190934de0e4819b03dd34d624f8d338b4e14a2698c7fd04160c4c1494d2f87e62062696c791103134963a18c5c96a7349452683ab070225ac4938b529a4b349452d83ab07020984529823d172203cc6968a3b09be3414346883b0f721c72696cd2514b60eac1c0826114a6096411e8b9101e625ac4d089271a52074408b8b8d16ee00941f9840b0812296440c80790efa1e4425c8a511a571d043814d2992d62684694883b0f722afc38c86df14a934a634685f89a4b0eac1c08d2504c2349e3e18a529a4b0eac1c0825912d6249c41686a3158f2b1c5274d23898a1c0a690c3f107d2067c5604d1f87160e444ff8d1d880e120a68dc9e704be294c182830d047a346c52d87c31a39346e4f3825f14a60c1418682e9047a267c49289691a3a1f1468d8a4d09be1c6c28688050bf62fe41b981c1009e0214436885a9a370c341858d1b107534763fd87190efa1b7c3ba8a549a371ac4527868d18ae195c41f8a588f631df43ba47af8f5e01dc3d84d19835634244134d178f221fec3fe8afb0b5e0b244244d13907e29643dc8a3b133e25a468989e70e761d045298a510dae1e4437b86f50e2e1fec3fe84870afe0b2418c84e51162345647d88d09a271ee41248a530e661f6c5288a550f221b643fe82770ded344637b86fb0db612ca687c26107013436195842f07b9342e13383889a1301d403987b29a0f13cc3954d0589be17f2681c0fd0bf9332e3368ccb1035340621b86ad106133fe18482ba99fb1a0433f807899f71a5c3698cf98afe17da67bc47508d20e0267ac5b70f761e043fd4cf386c20d740d480ee99e3112c088838295e32bc401b870899df00d41128a9a99db08943824b89808e2e22675c325064628422a7c64f093a153a674c6d70db22a02436c8fb10d9339e24a854e99c7))) (q (q (ReplayFast.packedGroup 6 0x1a7c41848cd9ace205a091cb53142a2b341e189cd024623345268bb18d323112466c123159a11d44664bad81a210041a548cd975a352a091c12314762b341e189cd16a628541db89ff06460e2c1e5899f12d2296c2db88cd149a03f41ba837705f231cc34d8697176131ce36985fd03c6136c5d848cd824628ec2db8acd07862334314883f14b227345a98a15076e27fc191838b04ea267c4928d3b18e6354c40087fb10760b343c08a550fb6294c6ac8d5b049e35aa6bec323072235ee2008d1b10352b1e1898ac69a37065c1a54c27840a0fa2566c12314762b3452d8d1b14b210342db8d7b0ff620043be83130906077c61386d49af7048c51d85b7081a2eb4526869918ae1b4c32881df09060c4c60f8802975b1ef45d68a5490d3019447488689a372334566881310892cae35185f6959b2d4c50a8123147620fc52c8b2b149a346c5664d1f8efa1c2a68dc5b7133e24944b487b90ff61e0452a87db14a6137c38e87170bf61b842fb869715c12b365a98a15119a295c0918a3b0b6e09d44b589a110761a3462b86d30cae077c5278acd063a120c68f83f31a360c4415a8d7394aa35963c0881896572d4c50a88cd14ae048c51d85b704ea267c4928d5310761ee43fd87810f221e643cb8a5514a21f6c5958a5313fe356c1918391175a0fcc1a4834b043e227c474886900ca19b40c786d4975b25ac4938bac9aa71a343588c571a93195c52748cd919a29344208a5b186a210452d88cd149a1ee43e18a530e721c9426a8d489aa30c8c07e8d509a93210452d8b7b8d3217da466c8cd078a048c4218b7b14b133be079837696f728ec2db896b1342249c5bd86171016016440087fb06261e4414e8cef14a135063498d6496f72a6c5288abf8e7e204254dc7910ff523363dc896b124e210452d87c314a61ce4393825b1535212e36b8a508e5b212c008471591d22332091cb53142a048c1db89ff06460f0c4e6838b0e5a29443a08abf01fa0ddc1ba8b7b14b630d411e87b90e292dee091838b16a628541db89ff06460f0c4e68abf01fa0dd41bb872d14a20f2c41f8a5916f60c8c07e837506ee0be411e8a510e8209d46a48a530e4e1f6c6a08d7a9a930c8c07e837506ee0be413a8d5b188a20a44cf89250d3610f46bd88bf11fa35225bdc829047a1d044cf89690f72354c3938a52957f048c1e189cd16a628541db89ff08fa11d41c5872d14a21d045268d7304ea2dec5298abf1a96296a6b5cd49063223f44594d5986ee1c7407984d50c152afe41f8abf14b12dee3a0896b124e13d46ac4abf864625ac4cf892512d226846ad8d6b047a093c5bd8d7b0f321e0452a8abf0362352447e886f1166021418c85af100135263cc8d489af7267c4928d7c96f725ac4d08b7b10760c4435882b5149e29546bcc65717d935ae4b589270e321b7c6b54d7398e635e452d4c738f7220fc41d8a590d1a1ac4527865718e6205a396c12307162d4c50a83b713fe0c8c1e189cd04ea35cc6bd80fd06ee0dd417c872d1afe30d452d4d7f933e249441f8a590f2235f63fe87fb103216d420083ff15730c640328ab911651cb611e80fd0f7235f452d8715905617f426a87150e5935f641d868d1889232e47c88ca9af729346b981231a76296c6a58d798f721f0c5c58a529a770e2c5a98a15076e27fc1918275133e249441f8a590f2234ec3dc88190ffa1fec20083ff0b6a019443188fd11660c646bbc2ef1aeb0bb41b94d738e76294c0918b53142a0edc4ff83231a2d352e6548d649a870ad41f44d178dae201a689c3f3018e0d2a464c8fd11912cf605e819d01e12be6102823895b301540a84ac783be120a2c1c40d10890a463c88d2e8247048c5a98a1515b20a4418e848108f22b1c5288741167a160c52d8af9139a03f46a14af9965627fc5a98a1514ae0e446a5458396a6285456c812305222b1c528831d063e11e459e8a570be62cac4ff83910646120418983cb133e24944b48829107e29646a589cd0c4a03f41bb837505f2344c68b81e503c610f445f88c311fa23a4431887515f202143fe85831005344e11e88290e820f2c4cf8969053208946b98a530e4e1f6c6894d739aa620042fd85a709aa14ba6a9cd6d0e2a07142fe4d4b942a27fc191874112d62684493805502a2031c1a6820b053235141398d4b004212f427780f10a561c9403a85970b75351610383e8967b12044208d4714b627346a98b3c9a270aec1f44b3d8e82358459e8a52958f0a4418e831316a6285456c8d45158e273407e8d1314b6350e61a87c31ae6294a563cad902460a446a2847909020c74189896b124e01540a88d1314b6350c11e8b9314a6096c6a584ef0e4a1ee46548ac69a97352c0124d738d3230d42fe87b91ae313543924d439a26296c34c8d4314a6319c3934b3d967a30d26a9c0fd047a0a0c43b89ff064635461c783769a8f015430f81589a8b0a4418e831315b21cec5298d439a7a344e4b589a1107e29643c887fd0f7220ec5668a4f11a3195c40b429196a6285456c82910e822cac4ff832311a20fcc23d8d4506461d04408861f139a03f41c78d130646350a468cb53142a0a4459589ff06461d0456c899f124a2684493848303be234452b83911a2e0a7414d820b045e08f41a4834d06ee065407e8101139a036c0f6887d00f223e42a8886500ca0ffc52c883f0f56) (ReplayFast.packedGroup 6 0x7400c801b11d538b625a8011119d38ae46e853c9c43123c2bf85db0bb2033c28285591c4138a636b86d914a61f6c52a4e27864a201a6ffcdff02d138960da80b5030e05a2711c6d70dba385a710c4b5118e345455a86e309cd387e2188ce49c3b221464a4881836a058c0b381e71102041270dc1e71c33215c44b48db83ce14f446d88969c2f01042c284e70022235a70ac325100e0d3467086db0dba035c06783f5156a2fcc709c6651c2312c42ec4e0f909e2372706ca030d1e2802705ca4f0d1e2932704ca630fb62982703c6530bb538161fa8ab09c0722440f34e018ca61b343678b8510ce225c0f381870c6537fe4458aa09bfb1b3c5c38665157937ee6fd8395073627e26fdc9df072227826fbcdf71bf31a4c34c8a5c9bef29a43478a749beb0cac1b94df38cae29c26f8c6b90d7600726f7c5950b3e14ba6f6c2b71a4137ae49e8981136e276436786cd03ca078c6f4c5b50b5e2af26f3c0eb08360d7a6f2cde513c20e7c4e34de5872e0e544e14de383aa05fa6f0c39f009a0a026efc65714e93776264870a9bb70c2418682089bb309943974dd7944228d46e38a909bab025c2cd877b05b60ae26e9c9d519ea272a602c6df1809374632b8a6e9b9f371c6218a1e9b9b2a345438dcb8f761d826e4c6d90de9371e21788309b8b27744fb8a4b1b8716dc6e0c04d0a1936fe53f89f7150e320c5124dbd8b461fc46ddc0930d891b0601a803306c11af636080950d7936e6048808d0d8936de0ec811e9b6b0764092405b814a016a6d9c7810f2229e20c1c0e7035e171c0c14db18cae29aa6d6c9d101fa28624b3c9671b5a205a6d7c119070536b640c83f90cae280a16fc32105be0b543ba4dab81d205526d4c65711d5369e64488170f2228126d2c7270e5e146c3a64b778092011c3974af98ee60b6c3db498b8eea1c2c4b7c20512dd261e10c8b0093070d841af82e1046d259e4b3881692ff18644bdc737102125de30c89738e7a204216dc77305b61dea4b7c2d7046925ae54f84c90a9a1dca4b3c6571459258e10b8afa804b24ac012495f924e257a4adc91b12b5255e4a1895692a724fc4a9494f928e253a4a6c93b12992406491890091fb245c47e48fb921e23ea47cc93711f123d649988f491df244c47748ed923e23b2475c92f11d5242e2208b768133242c04c48e9921623a2470c90911c1010e01880428073240c01c48c5804e2312482c03515f1016e018805a80af00c402b405980620162028c09d00a1013e04e804e80a70274029405180760142027c03b009d014e01d80528133241404c401d803a026200dc01b0131006600c8098804b25bc012495f92d600924adc95f0049255e4c3802492a7260c012494f931600924a6c97f004924064b3802491fb256c01248fb92a6009247cc97b004923d64bb802491df255c01248ed92c60092475c973004923a64a7802491c32534012408f811e0092046c08d004901260248024808f011c01240438086009201cc039004923164808024812302440124045808a0092032c8c500c900464628010810b23a4042485391d2214a46fc8e911c1219e47a886690af23d442b485191ea214246dc8f511bd21ce47c8872909f23e4427489d91f22272442c8f9110921f647c887c90bf23e442f48ab91fa236a454c8fd1155226e47e889a90f723f443d487591f622a2374c8ef0dd121ce47586e890d723b4374408590ea0212433c87301090196435806490cb2194032485790ce0192008c8570021214e429801090a32144008484f909e00426b6c7c31ad92b8601e8ae0954b00fc5524d19835234625dcc7bb17712dbe22b8b6e9a0f1ccc6834d478792351a6d1c3ad19e12d361c88b4c95df01245774107807a041a0f3c09f03cd036e01580da8633028418c421d805a087210fc02d043d042601e8108820b00f40824253807e094a128c03f04a1095601f825489cb010427244e9808213a2273c04109cd12d601784b4896700bc25944b7805e12da028c02900a1013e014804e80a700a402940d9805603626d0c73d18b92be616b8af898f30eec43b4bd58c2e31e25e7c03717a92bd601b8bce8b7b02ac2de45018092140227ec04909f913fe02484fe899f00dc267405b8086016a2dfc0ab0b7d16ee05585ba81db00cc07640ef806603ba078c03301e10c86054832080af010c02b405980860162160c2c115e907be05381ee95cf0124573411d808a047208fc045023d0486022812084e3011c138426b808e09aa092c0450249132e01b84ca847700d411d426f808e09ba139c04704e509b6023826c89a300dc26844cd806e1332269c03709a508e601a8238846f00d411b4235806a08d269bc0a71a6d2cf60198b3c99cf159c6734bdf806e2f7a6cfc7a30e09367602a81589b3716e42944d9989f61cba6cbc5490ee536563938d93847a0dca6a0c5490fba1dca091c123088e296c2148b71106235045264d918a9216926c7c2af0ef1363621a882e9b1701540ad4d89845e0a7269dc6a3149d21be117870490c7354c3e8808510de23f44318d3b0f1e1e340324d878f461dcc2b387029b0b07541f54d83819204c26c0c2af07d135fe27d85a490db21b40424d6b85b60aea6b3c5a70da53566286850f090e12da6a9c66d1a97100440d4d3b9032205c20083ff0cd60192639c2fd05f60dca5a9c437159b)) (q (ReplayFast.packedGroup 6 0x17634c8e6d00ba018c2e48a6512da3cee1cd8ef89cdb10c434c869d0d3e1724494896d10da37a44488e6c9e730fec40c82c707b53cde3e58e469e6b10cc2188aa09c331b3c36681e70aba3862799cb850b1a1432798c79d12c539561958e549e5f20c421884331036205c3668eb307f6157455e4f2d932a006400e801b11f93cae550879715753ca6759886d1e0e22442ae8e6c9e4f04a436748db89221b3c36681e70afa224446d86e71569236e2ec86cf0d9a156446d4d498cce3522792cdf31911380e7188eb30d9e21b40c78e029e470eb47314863934e25c44968862929314f4471806512920042790cee5149e3c7e32b8c889e3b06ec05a816a9e3716ac26d850c9e3307040db81349e2f071434b8aa09e2b006c4774ec3864a33841ed882f05a23b0a789c01b12a52d365a68918963318ac58c88310d323c3c2e089289e23267c492862b14ae0e6c787c32507f232246a983dd106219ac34f8ef68b6319ac2d84f0d8b86279a5c0c9551222263c218843307f23c346448d531032338433582d117022aec41687c915413c364aa8911131e0fe46448d531032338433582d11e0d3c2e05785f89e0f2aec7838aa09e13224c55081e70b561b4a783c69d1d662e1476bc66b1c361b4a6c1c89703cd1d663ac82a4805300ac0148b2102652e06218842f08660c9434e86990d92219c5508b81111e221c55d82c707be05ac76b8d829e0b17245264efb898e1c3277ac11502ad1d563aa8b198b86267a3aac32516323bd4644866b07f220646a98431086618ac1928efb007a001c01d8e611dee04d443483df0d9222bc416875505493bee3158863991219ac6a9843108660c941fc8ce11cc23bdc1068abb10d20f7c55088af0d3a0a94431882c9deb3bd477d4ef9886210cc77c4ef5864a1a647818b191de93c0e020803d0bf93bd6644866b1aa63bd2780cce11cc208345584ef58d3210c42198ef51dff398455d4efd816a17e277dcc890cd6354c21884330b9224a44b68ef99cc22aec550869d1de907fe0ff82549def0c94730834b10ae02c4447816a9deb224c5508b8503ce1b4a779c4ab14951d763ae82a49de30c94752834b019e05aa777c0d70bb52dae3558b6a9ddb16342fb4eeb8d562ea2774c6991dcf17245324ee58cce3222759c69d1d653b8e6f486cc9dc31b645044edf8f86281a76ec7bd1411142e257850a894b21b45508e870bb6034c0658bf3094a1cb2426cedb100e1be4198884c9db71b7436d872c9db31a642fc4ed7816a042276ace5109f22bc2769c86d154232544278bf31d0e1292768c2070571387e2198e1e9d7f3984752820d0fa63afc2198431105637f2767c6991d9b17244f44ecb8d8e1422764c859192a235c4428105019e139c75ac4af0bb937f675a81e71bf93b1e192834d01aa39847528b19105e20c434f869d05f621b4550889117e63a1c0f385b50da90bee17882fb04f53b0e17b8abc90d7201c2ee848b10d51f4e418869d0d3e20bc752820d005a0c947618215041a086401683250cca3a1c4348aa1100e1f4c3eb82f710d6122c1ed83470bb93b0e75d8ec30bb23b1624588069d872144427888f192a05ac17b83e096f33a941928ebb0bb60d1c5bc4ec190da2a845f98e870962178275fcea5105a20bc34f869d08623af64368c9515422fcc74384a5109e3aee06785da894b12942ec4e1d86ea31cc70e810696f30f745bc83da9d73176475bc49f0e153ad6448889310da3a1c759cb850d993ac64cb898d17aa2692757c4af0df53ab649987a10f7a24ea755c7bd14f13aa636c8a629d4f1ff43fd83151bd13a9619283f701ae0d2a751c01d0032011a750c5c114b13a7e026827e9d3b170c52c4e9b8f4a1c2a74cc04d0a1d3a5e3c985b50ff53a5610c8ce09d271df424f86fa9d23086437d4e8f928226ec36786d30ab6239e03288e70ce52de617b8b789d1b1b843718aa29d17196c7084e898f7a2a9a70ac2191c293a1e334866515753a161cd8e61864a3982741c65515753a063e18aa69cff194c5f54e7d87a20d2a73dc2050e1539e633285b09cef04540aa4e758b6e1ef43fd4e73935e25e455e4e718a0a1b32737c6e5100d39b60f386d49cd7091c1218aa29cd321b44634e678caa16c62d886cc9ccb1c2438182e30469398e08a83829cc30fd410a83489cbf0a0413f81f304a9397636686551ab1396e68a88c69cb316dc5224e579886295272ac42f06e9394e2d084fc9ca31cc43924e4f8f7a32a2726ca8709aa26fc4c489450baa1c94395830d0fde15ec2e28e3d015a04044a78267144938f60088ab511ae21e42738c570cb2195471e821517e538e6247858d0eb638e40dd86389c971b7c543848f137e26244a287331496136c62b85b70cb2195436981b51c721fec40087851c930c5455e4e398dce1d6c3e08639192a059c4274e3787362c6c4188431086620b42fb85f91c62010424787110b1a38e464a820d1c6e21ca723c315100138de427875b1c6d391621984311579390e06d885110fd390607983829c7f059c5584e05873203dc7028ce09c7307047188041086220b42c6886710da21fc44b8e3d0c661b3c0b18e389c7b0c9432c865517e60fd41a78ce1015e0e6406d4e3b8b6e143271cc3d103ce0e646704e37816a18e271acc571c670104218882d0b1a2c442734e318146027c3694e2f9352) (ReplayFast.packedGroup 6 0x24444c7862b170220c45be869f1aa60fe464488190cd63b0a3aac05d1dca218c3aa8f1f1e22293a3aacf211dca1d52431c05d1e961a4c58c8863125a269c7874b198baa1d5458c4f4b8baa20c43aa8f1f10c5236e0b288da9e8b1c2c4b787789df325bc3824ee78cd23bba771ce871d052cfe28185b700b6188459f86d29d8f16dc74c4e9d95121b6453d4e8f8ca233f415f8e838d9e1b340da8ec69c7b04a467d8e3c9cbb16dc62b81930da538de2b188e69c6b16cc3c187fa925f0e6c74a8e9107e6307a3e9c6330aaa18e202ec05d0baa3b9c3e989f3127a26044db892f0b8629c42e08a651bd7380c6f54e1f8a7a18e26f5c831105a1f2479a887b064a37ac1fa8215069e3c2c06d4e038cb2058c3194deb886610c44338e1e925f27cc2e18a7107322ff47308127106226044db882d0f923cd449e8431157619546f547d39dce01742ea87d3130a26ec4a089f5125e17045338ef9073626ec4c28831086210cc4168e851c063a3c0f388911dda21b2497c7d313ea0e6c4a089bb130a3b9c02e85d51d0a2ff44978a731c6a38dc7414e35905a20c40268e671e8924be2ea8e9c8fa73b9c4168831086210cc02e83250fa6263c4aa87c910ce225c49785c10b8627a44f5883108663b8c0f381870cb218ca497c9551222263c2ea83250b8627ac2e0880713d224bc418882d0f923cd446487c308663b8c40385f70bf238d471980f7025a1b2c76d8e5c9df30e6c41884310866380c77c86550d9e3acc6484f498da6156c3674f33809a3cca4d4c2690e5d24be24785f68fa73b9c02e85c3125e0e6c4d48b1b1d0a38c43e946358c6a14cc3b94f0384c60e0271bce31106210cc4168325100e17dc71b86db0e2238ca497c39b17fa2c6c742882d1062310c3e4892f13531704781492f9c6210c42198de91e6a1b3455d86510caa157c2a88563125e26a45378e9116763ba45354f47833a02f40764f459e663912781cf0312d91f4e41687c9106210c421987d29c0720c42188433064a0fdc68d8e0306951f4e3e988671a36387e44b8e1e9e7f170c5384f3b8b6e3bc63fd8801059a0c6271dc041007638ec4b24ee79cae0172741c5c114cd346e1928d1a9caf170c6fec5c11bed02763288ee880fb1ccc5c5405d80ba01f44188433086202744c7895513d6279c3e8c65317d6380204ec831086210cc416809d07321f44492899f12d2295c5278e850f922ff479a8abb1bd2195436647d19cfe2fac53886690cca1f4204ec831105a0274492899f12d2295c527839b0f923cd47428dfd0cb23a0a6fec969133e24943e9c831086210cc41687c910ce225c1928e1f1c060fdc1a5409d9062027432986690cca24b44b889a71e7629c204ec831086210cc04e8a71130226dc700409d9c623cfa03ec6930d3e1a744968971134e27ac5278a7100fa3a1473687d308623cd44338e87112e079c6f486d480bb0c94315805d013a20c44168433086237f44c7891112aa27cc4f386690f922a844458e871dce0e7472b4ee7905a263c4188431086625543e48867112e079c2e489e91dc720b43e1883108663b8c4034e5787ea0c946708ef105860f7a6fec831086210cc41686511bfa0e647738a591342249c492899f12d2295c7428e570f922ff45508abb0aa2158c2af8b3b1dd23a445284ee98f42209a773c399106210c4219882d0cd219943e8893d130226dc3e48aa110d7398474347d181aa0e644188431086620b41928e8516360d347188219041a3b3c4348ba90fa221aa6fec831086210cc41683251bfa24944cf896914ae0e6c3e48867112e3a1470f8d1b87ee346a70fc1e71bd21b4a6fec82d106210c42198dc7064a19a46fe893d130226dc3e48aa11d0e17241fa821514ca0d3c0678e1f0bf13b8e2fb86d3091e16dc7194dfd906210c4219839b1d0a2c6c7188dfd1e063b8a04ec699013a3b3217bc3e107ba0b1417b8e871541027634c8ee91e0a0e6436480d51dce027409b4ee78d3218ac03e8ee69dd31a647748f049e8713542864ee98d323b9c77485c913453ba634c869d0c560e6c7428b1b1d0e3ba477187d29dd33cd4771c5c912d901f634e869f1d9e10c403e4ebf86f625723e9c39b16363afa02ec32500ba1f4c418843308623b8c4c7891112aa27cc4f3839d01aa3a941a586cd07ea37a2771c831086210cc1cc8beb124a267c4b48a571d0a2ff47714b79841a0d323e9c62b064a1a7c34e87d3131e24444aa89f313ce0e7406a85e11d4a0d2c1a683f51dd22de44174f418f421c2a774c69d0d3e10c44158f3510da37a455d88b10ac20c643ff47d38d321f4c7824bfd864a0fdc5fe47d39e7a3d043158f3d1dd201f606a83990d3a1a7c1928ecf00fa1f4c1a64f418d3e1a742188ee91d9f03541cc83251d0a2c6c1a6820d094a00f401d813280bb01744fa898f1322244c4aa8ecf106220b421984310f72310c3e48f4113e1017602e8831105a10cc21887b91e8629644d08927133e25a472b87c91e813d0e718882d0f7220c421884331e7e2a3c49f89b91302310c3e48a891e8321b444883250d9e079c0c283f7030e2aac1ef829f0ee93cfe418843307363a147368b1b0d9e1b34763c1e7112616d455d405d8d323c1402e8f3d1d8d017602e8f3d8146027c36a4ec78d3218ac2e48a65125225b475fc39b1d7e3b1a02ec05d0d323b9c736c39b1d49)))) (q (q (q (ReplayFast.packedGroup 6 0x79a59fcb3f16131b9c40348db951a1bac4df8989128a0d342ee85db0cca1b1c74388650ff6200c46988071196163c3e087bb04f21b9425a8aa10a1a1a6c274478380ba27dc5488a5b0f062c247368989128a0c942e48a750ca618cc3178ebb11b6201a59fc66510ca201c372884e961327dc5488a5b0f0627743758e6d1d0a0e6c4e089bf131225144a3832514d217e40798e831dc61944332889310ca2c2454687a11dd20fcc59d847506922cfc1058a4b098a1c2a584c8cb0bf20c9440386e50dce213c06780ff0bba3c9425a47838dd639b474289bf128a0c9406a8f5507e617745f586510cca3ba44328a8d1196209c403877d0dca12d42db8bcb0ff6078c3df87c11d9d1d5e26b85f6838f395c02e8a9113ee0e6c5498325038e1d5c53f82191d2a0d341fb85d5131225142e0880714d21b6c36e875f9e16390a3abc05d0b8629d43ab8947138226fc4a28dc51c063a3c2fc475780ba27dc2e1839b1d0a017453a89f71b8a26fc4c48945064a380c40385f90bee123c74186550eae3ba41f9834b1e163c023abc48f151a1b9c36f8e4b1c99071e02e89f715220e6c2ea89bf1312251419281c714fe08641a685c314ea371406483250bee201c2fc86db0dba1b5c71e41c780ba2a444fb839b15260c943af81c707e6208c56e8348838f01744fb8a910736270409380570eae3a1454987590f0605940f181c701f637123c1c945137e17545fe86eb1a36292c3af83250f06194436685af0b6a01944718b091b8b17045344b098d9a169c2fb88070bf218bc26a848f0a56392c29e4783928a26fc3af8989064a3ba45468e6f0b8229a42fb8b09100e17e410586e71c0a38e43c18ea69a3716dc733804d10ca232c6ac4b098bee201c2fc8e4b0e1124be05781068ebf127c2638ec714951d5e02e8a911cae01744fb839b152626244a283250eae3a541a4834b14fe082c063875f18ae292c263892f13ba186c2f888210e1524be742839b17fa1b3c36681e3025e21ac17c88e785de09fa3afc05d13ee0e6c19287570692083474a8a7f06963a142ea89bf128a346c49788e70caa2194434887d115e036c058880707be18e417a875f0549239e2ea8a93138226fc4a289471c6e239c2a8855b16763bfc3fd492f93ee0e6c68d832506960d241058a93137e26244a2812701921d6432a8f011cde201c54686e1091e1e843828a870e6637123abc05d07a21d5c2e1863314e91d5e02e8b0907ee0fcc4fb839b1d0a175454989bf131225143288f190eae2a34774882714fe1df410c8e97125e1fec37b88650b6e1b6c46584b28eaf0f3c1e883f7064a3d8432a86391cde219442f88a5100e1b9c36f8757109e3a9c3fd8081085a07042db8255017201441a3827c9ec338dc47385550ec93c6602e8b0907a20fdc1f989f707363a142ea89bf128a0c9477f8a7f04320d3478c865510ca019443e88e301b6003440386390db2162429e4f199c6e239c2af8e909dff0bf43288a93137e26244a28ee9151a1efc77f865515762a840e085c10bf229a277fc65113ba10a454985d5138226fc4c48945128e38dc47385510ab6209c40187ad062601e40f68483075a1f442168a2496130fdc4fb839b1d0a26fc4c489451dfe1b3c62b86cd03c6292c43582fd05f20bbc753827b0efa082c10c8b0914fd3bfe1e883f707e627dc1cd8e85152617544df8945064a19443ac865510ca3bfc4658f6114fe086478c88270efa1fec2db8d109e3317544fb89bf1312251417e8f63154206dc78c86d3009a1fcc6884f638b1218e27b0c9bf128a19544328b0f0ca226247748a8d1cde3d8431c88070dce1d5c4278ea70192070405c4f61937e26243dc82fd0f761efc5438aa103823c640268a4b09ce01f42fe8a688eb3170c53a420184021d627afce5710613d7626d85f69eb7187c4b94f598f2e1fea766cecd13d537ae556872480bb01746f58f539ea63b9441886991e3e3c127abc7050e161cf42654f5587322f827a9cf530d323d546444f059e0a293a7aac6671e0a35227a9cd5307f2322440c866b0cce24944cf89690f322da47224f518b8637da6f5ce571bd53d3e18b87990ff93d362e089a2814302844004deb80ba170c6f58f1f12e137ae41687c9106201742e183cb1912354c4b3866b0cae1e6449689a71c89263e32b8c5690d7028c6f447d19c623244369405d80ba1f4442189f48fa301746f5884314b221ac5398693137626143e84943878e25ea488c5b70f861fea435c98f10d5225e39b8b8a90d725044dd89851062371c4168429086610c451189110f721f243e18867150a225c4a18a4910d63c924a1c9bd12861cdc392872709de13cc133826912ae3a8c08b83828fa320c421984310fa125ee30f897a98ef045430b8c769e97123c2734f258b6e1b4c72e81e69e2316dc400486b873220b43e48f3510d6315a6f5c05d0b863c445398f250d2625044dd89850baa17046f58a669e4b1a4c4a089bb130a371c418882d12221f243e18f35150a25fc5248e671dff0e645fe8efe9e23210c02e4f0f83c62af2786c5930b753b0e68b8a7c97030fcc58ccc1f0ff9263e34c85c914cd24461d787559086288a02ec05d0eaa218c3aa805d0b863c92431cee514ad1d5602e87550736218c77289e690c71d541cd805d12220e6c2ea8f0c8eab01743aa886312233c7c4f5486392aa) (ReplayFast.packedGroup 6 0x5c00a8013161a0cac19188ed122e404e20383e8a0230c0c190500f8e762402566c433159940362db900b9aee2002804c5590ab61762803c199200b06542ed500392663ab438550018f921a744164fff82a2243a7fec3130b4e200a7fdc3f910313fe612e8449070d3f0e01b80351f853fde3fd86c718853fd621a8c73105d3fce15a87749fe31bb440b4fef848237d27f6c0d5069a201c7f5c6f10bb93fa62eb834c8ddb201c37685d89fcf0d347f2c6f30bc13f8e0f286d49fc3086437b4fd98432242448180271dc63f6457e4fdf8db61b7455a4fdd907e251a58ecb1d11dd3f6e3e187fc9deb00cc0188ef49fb31b6c36e8ab09faf1cdc49b4fd5806e00c40388fd38a5a3c342984fd18e6e13f27e7c7310e113f3642089469f9721040ff4fc99d76086c1098fc781ae3f1625884a915613f0e3be87910e1624ca7e0c033006207ac08881509877086c61d4fbf8f4a1e8c03c4fbd84921b841bb8101109d3eee1e08fb981d20d7a7dbc3f306c53ed624d85930a013ece27084e315453ec6211842500f13ebe24985009f5b0fac16c83f09f570bcc0fd82a29f5308c43824fa7900a0d227d2c45707d13e8e2a984b29f4308c43d287a306ba0d840d48078955f084c5574f9f87fe3e763ce88189f371b7419388068a0b1b5c3e185050e2d3e5e1d483809f2b01047cb45058f8620b42c58505008220bc7ca81c50dae1e44050885911ae1bd42c584870d3213927ccc5c9134d3e5e55d8f888a0b1f0c36b87910ff6141437a4f9585f22e4a7c9c80706ea0dcc37080f501f22a927c8c65d0bb53e3e1dc88769f1b1ae43f2883a9f17074408e4f898b163e1e0e28aa09f0b0dd417c83769f0709841d982989f030324194834a95ef379c57b4f7f8e8201542964ab78dbe2ada7bec6ff0e0215e27bdc01b003a01127bcc033006e17c2353c6a710591f4e3e98e449eef07d416182a49eeb139c2fd4f7383f2087a7b8c0d502653dbe28285dc9edb19843318e449cef0eb473b4f6b9e322a82426c0f510993da624c859909f93d9e10c8c9c9ecb20b462187c315013d8624f8c128143028c0504f5588623a525afc7ab16bd3c963d08035006e1c2a78ccedb100d3c3e19280cf02ce02e277fc041007a17ea77cc85b00a13bce31c862f02ce058c32d8ab09dc712c43c98e909d9f12ac32d85d89d97346c5294ec797d6296274ac7cb105d3a3e40587029cf338047268bf31cdb19ac3cb88169c9b19b4721c3fd103538f62e089fe9c6716dc62b85b10da619b47874e15862e200a702cccb0b622fca700c3fb0fa31e6440c44b78efa2b8c38141ff820a071c5078e391326256448a8ccb1e5e199c32b8e3d13fd04160e38a0d1086071c5068a0f096e07fc08242f786560dd470e80af016a0bdc2ed41ff941627fc4ef899312b2245471c85b71cf2315c418882d0cd21f443e48e45062e37841688802820b071c5058a0d096e27fc4ef8a0f03fe0e541cf8e3913262564418882d086610c43e187c91c02325450185c9110a28042fc85f7020a003471941ff838e283425b89ff141e38147218e39085e10c421989fd1326256448a89df105a38043e187c91c2a280c79a8c95140a17244528a0103fe17dc74385d9090e38ca721c83116e2390a725c2491be938160e38a0d096e27fc4fe8a0f1c0a2832721ca010d2617245014e059c0a38e63498a030d3217245004e378dc6090c38c4e158f721ef43e18a091a36281a702c9df1326256448a8dc7106220b4621843308621ee43e187c914122a8464a8a07114a346c50281ff094a3a1c10786dd0d9a1fcc37b41ff862e1e5410b827b03fe1bda68dc7a10e661e0e77c8774896f071c4ef84b71c0a140c3a685b71c2a1e0c68d4e158b6e283c026850d09aa395c41687b90f861c945034e05838e283c70a8e371c0a38e271ec5c3140538e6507899312b220c4416843308621f242e186cf1406380c6484e15838e277c25b8a050baa264c4ac8915141e38dc72b8eb3106220b436686cf1e6a16d43f981e51192385455d4e379cae071c4ef84b7140a1754507899312b22454418882d086610c43e48aa11192170c50186590caa2aec3ca8e15842e3442702c6990b8228023c1c1c712b2283c72b87d0896f071c50784b70f0627f468dce5718ad12de0e38a0f12b2277c25b878313fa395c2db87d1906220b4369843308621f240c987d0896f1bac2ea8a0f0f0627f402685b70a1a3a64243855f096e2324507899312b2170472b8a0110623c6c79a47838b82280434c882d18861f0c5048a070f42329a0e3c05d038e32247728a5b0b86377a0e3c05d1526210c02e89f7137e26244a28a910736071c52d87831c2a29fa46dc6cd03721b523c1c05d1526071c3c189f71522296c7368e85064a236c32888211d7626fc4c489451c6e1bac4df8945151a201c2ec848b093e1c2c4b787750f722cfc4328869119623c425a879f180d2cfe2da85610ff5236e54989f71cda3a141cd89bf1312251419288db1a362a3470280cf167e38de40385d90dce1b9436f849f109e2a1c38188650e663bca702cc410695346e1cd89c1137e26244a28947064a3ba41f98b3b06920d2c2a8820b019e3c043858807091e127c26285d91d96292a46dc9f7137e26244a283250efa1e8454688db01aa033c59f88070dce1b94396884f112621942da86d50372)) (q (ReplayFast.packedGroup 6 0x1ff45eb87c320d311344a35067806e00d43844ffd806e00c401a87410e1a0a74298877d1ff941960dd8033006a418e1d28360993f00dc01a8c9ea0c3199c40d505f88260d8a82ec65d1035416e8288c94a0b3219482bc89d043d41562c58716a0a70c143ba5003806e00d48015051914a094a827c2b508b20fc27aec10306e91aae3558f5ca09b1ef4417504b8db6213a7e7c7391021246e3968f8885ef1a3c62241bb802e005400982f7127e40cc00a8013002e0bdc49f891b0376251c4098fcf12be3f54307861d12562ec447d4fd580da01c47bc85c30d113f3e00a8013002e0bdc49f8fcf11f6246c81789330376251c5d8802520964114480873d0c263f52825c1bb128e005c00a801320931a4c75650458cce315a7e7d02f12660bdc49f81bb128e199c822861f0c2e248c4958699006e00d45f18fcf126d411617b893f078e004c019803102ae056c0ef81eb024a368449185b70da940f633385d89ec73d8c4918fd78cce2b427b1c61f1faa14147eb4f39804a3ab62e488ea8ba703541c7832319710bde17b8033006a174c48b840706c538663de8aea8ba70bdc48d81bb128e005c00a80130ba623bc70c89331d5a255c1c883231212240c01b8017002a009c0098035208e3d8c49b87090e661c2c491877d0fa2205c40c8401207a1f246398aa1157619843378f3911d53d8e1c88323121200dc013803504920dcc21a870b0efa205c40c840107fe1f0c3fd882d0e3a156c7ca4ead8646005c00a801311de38644998037006a1c2c384877d0f423ab449d8b0d0ff624dc39985b7124538661e58e191ec6239445c889104320e44191834d06920654202806305960b4c1408fe11d221b6c82390451bc212bc28381e70daa1b4c3498672a08b231c42d805101aa12ca7b1c013002a005c10c8391064624244818027069a0d2482390451fc21b7436d8ab50162033c057895f1f0a170c43688eb0d263d8c4165045832a242401382d3080a22f43c988689c3308641c88323079624240138f9f069a0d242008f2917e622248238e19019205a48225047886e0dd40e188309e531e6c748855f102d386610c8e191e513ffe05881689e530e447cf802706460d242008909102e1e6c432887d069a240c37680db015e3e147944e1987220864191834908020d347cf89091206009c40a8fe11d221b7436d855f156a02bc7c28f068ba7005c00a80130ba63ffc70c50458646240c01388071f361b6c55a80f5019202e2821c0d51d691f461ff87d0a08310dc81fc0f906e940f64848903004e20b441787fb038a10d42d685b3157940ee00b801500263ffe7ff8da89c33174c01b80351c3140de68f88168ba7246c17b81bb128e005c00a801312ae174c47d8013002a005c1e5903712be170c4758693188a170401250398d2620c4319842902ba0faa81bc391064603545f0834d059e353a81ac6d5026e16dc0294d4f81aa24240138beb0bba06642af8ba5880a215c45d45d38786246c1c88323006600c42e9815103be07ac240801500260bdc206891b00de01b40188071006a0a4c14e823d06e610a41f583e902fe0c1415d809904e6152439d87dd0e42248c2df8ba50b49174e17b840d12360e44191806d002603cc1ba842907d607446a7812485ef246c0dd891f0ba640d481b890f128e005c00a801312a6255c80f88fd072240e421789091206009c5b88acd105e2df417b5039802a004c00b901f11fa0e444a3842f065600cc018895f00ba0f0c1ba80f302ae18445b8892aa06f004c00a801712ae407c00b80150026254c4a3842f006e00d4597903703fe24dc64f8932a06f0e5c217832b1212240c0138dc7105e2df41ba81c318e603d47b550358026005400b85d32067210c4ab501d8cde205a2e9c91f002e005400985d311fa3c7c4758c891fff005c00a80130cce3ce62e1895e8ba706ec4a3891f123610bc1958909120600cc013803506c20d8c1c583f31036393479c83db16a62df41b9866b17e60bcc43641bb837620e42e94ef786c2118c1b14db5891214ea2e9c013002a005c41f8957037601b481588fd1dee23b42e98de31b52321c1f545d38376004c00a8017107e255c48d902b11fa3bdc476868d006600c43588649125636d41f58c4508f611d47ff4467806600c4233846302a106ee2e9891b002a004c00b902b11fa21044a9901d037620ea818c1030bf13bde00b801500263b94644895f0b8636a20ddc017002a004c41f8957064624240188027006a10a4223846b08da0dcc1ba891f047a0fe46448e4d05260f74335865711de06ec77b45d38ba640ac48b502f8cce3212816c8571176100a815c033006a0d8480ac47506c5174e00b8015002600dc01a85d3004a20fc4ab85c91b52386664288171a3e24ca2e9c91b202a17cc70c892708a201b400b801500e2004c2e986b7107e255c34586671dca2fb4476894d02f2193c3b883f09c33005c00a80130362170c475868f188a3864814c83f12ad409e02981329c33004c00b80151212009c6d48ccb1036205c1698e18a04b137c491501b806600d480d501788f20a4a80ac91b202e1f8c49d8017002600543f388f9089e0c2480a5023888e408620683e8a03f00cc01a8c22a03b0e2c1c886c1122d406e1dd8360a033210449f501781321f8449d8017002a004c3f288f900de246c15d8837202b) (ReplayFast.packedGroup 6 0x4c232435b924601c449981bb0062005c00a8013006a0d6c489829904ba098411e88f917262e5c36b8f83128e137c38c8383004a1ee408d80990d7220ea77ac361122d0d6e1ad89229c571f34417435b84ea00dc0388933002e0054009835b12be1b0447e82191ece3bd43c987910f2a170c7158fcd89461b6c37c4e2b8026005c00a88eb12ae23f448180271f9a3f541a6835106520c9c0c581990c6618dc42785871c553f560dd806d002e0054009819501a2338448788ed1f8205fc4854fcd8026005400b88fd1212009c5f9885711763f347bc83489f9b240c0138329064e2ad27bcc013002a005c4ab84051ec720fc0ff4ef5802e00540098071126600dc1ad895f0d8223f410c8909004e1bec37b84a3095a20141a4834d032a170c47585c112563bd45f982cb0502141c4014ef580e224cc10c86f7100a0d3436e8903004e2ad43478f0a86b701c44998033002e00540098035095e3bd47488917203e0d6c69789569deb01c449984af002e005400987910f2a255c80f88fd0bba033c06b8fd89a67169c2954bbb81e62eea669c6a30bf10ce634785f8806f005c00a80130672257c7b1895307161b0447e839d121e0e6c4898071126600c401a8fcd11f21b5c6698293047a1c6c01b861b0c22248c26f892a806f01c44998017002a004c19c895f1ec6254c7e688f907161b0447e839b12261b5c0188035073a243c6698293047a1c6c26a81bb006e00cc0ad8ef51ef2077c495865109be1b54699890099a700cc018848119a6056a7e6c38b002e0054009833912be3d8c4a986c111fa0e6c48981bb1e72343a669c07112661b5c3878031006a186c30889230e8a24ac26f8cd305313d8e1c58017002a004c36088fd1ec623ec1cc891308cb119447c80711266005c00a8013108621044ab8505128d3d8e30e893f90863f5219cc339127e3f347b180150026005c1c58339127e1b0447e81bb0882247c4218ee512ad3d8e00a8013002e0e2c19c893f0d8223f483488ef0732243c81980711ec624ca834c1bb067224fc1c580711266005c00a80131a1e23e428290329f0700c401a8299047a01c449981bb172641a21a2c3450bb911960dd8031006a1ce47c1433988ca0e2c00a8013002e00d4019835b11fa0e6c4898071126606ec4848903004e3ce4687906f11f220141948327066e0ce457d86f90bb6158c2548669109e1e544324f398376005c00a8013085211344a3846790622dc43498f3888cb41ac487838b002e0054009906d11fa0e6c489906712ae103448f832520de06ec018803508ca119c1bf8292a0df01c449981bb002e00540098d0f1a2e23e2836c3f3002e0054009901f20c2255a835c38b0066005c00a8013006a0e7448b901f06b6255c833c3f320c1419637086e3109d40ee2d18772a04b1f8435a883aa03706dc0dc8830a03303547c85003875a3c9608a8b909a3f0e2464fc3ad023d18a6049811e80e318a449f884300e124ee185826c80e3005400980170c5224fc80d81bb00de00dc03880351276419c39f873103fe23b41d78441070209b404b830d060a1c2c3da877b07e219342a6493ba03218a600b80150026400c31481bb20d23c9449d862908524132314c037006a347c49b870b0efa1c2439989230c521ee46034629802e00540099003006a327c48f8629006620fc0ff836103760e8c0ff4c9f993e00dc01a870b00de01c41f59065002e00540098f252007255c8128037006a1c2c7fec77d1031327e8128037006a1c2c3be8017002a004c314903b193e20ec8018ffd00de01c4832c40d0f69400e00a801300de01b4038891f030205f4326809305721dec3da841d03fd327e00a8013002e00cc01a8363204a00dc385877d0c521bac037903b1076251c0ff88ed07d220644ab8f2520060aec3fd82e9193d409668f8937006a00dc38487331246005c00a80130e1606ec404803307e60d8c47e9025129a3c944ab83f911da11041f483eb0eda40ec41d8844a07701b400986491bc540963be806f00e21d3c3da9025180d40ae11e8388a04b1ef47ee4ffd9e4a20644ab4d1f802e00540098037006a347c3dd8ffc9a3f347c81d85a7002e0054009862911de40ac47e8e37037611343878809006e00d481287fd062a1c243a590650dbe25347928f6f12ad41960dd8909120600dc018802700261c5c38c880709aa08f4194852907020e241d686011256047c0d88fb2a04b005c00a8013204940ee00b801500261fec812cfc32051347e314902b006e00d44a387c303fe409464f8d1f0ff5409600b8015002618a44778037006a0c5468f87fc993f06ec1b38909120620bc5c2882d038a10e2314c037002e00540098035193e23e48338741124618a42e0892b17723ff64a68f250e16255c3be8f6fa076205a314c1bb002a005c00983ab193e23e483387411012249c7b786210c5204541c18429089a2cbc4a346299012419c3a089270c523dbe00a8013002e327c47c81bb075600cc0188f6f121e3bd40ab892b01e63ff481285fa9edf005c00a801303760eac83288fd193e23e47fe89231ede24ac5f58bb9129a3c9481d89569edf06ec00a801700260eac83288fd193e23e47fe892320ce035401b80350e161df47b787b90f86251c226883b0c0a0e0a7b7c1bb075600c401a906b052608f43fd8f6f0e3941ae0dd8313050e))) (q (q (ReplayFast.packedGroup 6 0x4126277872aa067265c00d8019003a256a724c7fb1e9e1ff471a85ad1c91407e017802d0df5403e393872509de099c0244ff3981a0cb44274bc7885e2a9c1b987b9178d3f7607180eb02fd36de0618db69fb3263400d801d003223ea7eac5b50cca243a7dac5311f6a14b2725ca611c9628aa7e4c361017e33ca7e1c4870bed2bde3ed87248027004c57b4fb180263ec27bdc0131ef52d7e0098b5e9f7f004c7df4fa180263e82751c0131d4537b60098dec811f004c0474db9802636e2046c0130119011600980448123004c04840478026011a024c01300912dde0098b7699fb004c67e4d2180263482679c01319e52cee0098b3a958b004c5624ac980262b2203cc01300f12b060098ac09557004c5554ac380262b0a7e0c83f13793e1e0d681a107d93de67e485da9edf1a8c4164aaf8db2201a49fc61b02a5119e2b3854c8583004c0238045155e0e14009883f129e0234047895b08ce23b423082c1127e353c7b78e89129917b60d586850bde17b42944f6f929e1dd479cc7b9154d353e16b82b8928f004c6a7493f883a2abc1ae42c1955e10741ae8013155e20fc4a7841d011e23a44a382e306be0b0447a823116be0c840d1848288cf2abc41f894f083a21dc1af8013011a23a449f882703563ce421484669e73004c5b283e902fe0b5c562493f928e24fc3de894c955f004c41f894f083a023c1dc83a308d6256c55788ed1e720fa441389471ad53ce60098b65011a23a479c81a102fe0fa456282d706c52abe009804700922aba79cc013011a06ac077867711d605fc3498b651b8e23b277ac39118e1359e2c08f86858325343de877d0072238446286d9188620bc0e287fb170a1bdc37a876115d61ff40fa848905ea021455088af0e5a30941604947802623a455587a10f521df441f89469a9f1ee43e18b7711f134161af8363077e08da4a3c94f0026011c022894712b60e8c1c249478026011c024894711da2abe55387b90f861cbc47c4947884a251c1db823706c606744b1c46b16c9251e009842511ea011c021835f10ee379c0ce820b046e257c5b286fb15f611b425788f9201e0a6a49fc013011e35ac5f2493787c224ce0fd8252921f1a643664909896212a455748bd8dae240c45e8909121d245e2fd858b0bf122f657d89631179243e7358aa104f60b3455d4909848e0bec38c4903842e22f61078ab083770eac2208d0e80e3004c023804506460c944ad8cdb11d901b61098327069900de226803187560e1a013c0fd0261005e06a8f6e802706ec0188013075a243a00ac7df1fe5004e0dd803100260e8c48b4013802e0054009893712be009c0388933043606ec0188037002e005400983af0756254c4778e8511da01b47cf895680db06ec220806d0026170c485817f03a20e2411e831704f5214e0e8811e81331a8c62140278026005c00a8071126606ec0188037075623bc10c80270692338440288ed0dee1df43c88015002e004c4ab840d0131009e01b8017002a004c01881bb00e224cc1d588ef043224fc1a680d1019200c40dd83ab066a242440380711266240c01386dd0db6214c45e8f789213005c00a8013006206ec0388933075623bc10c89091206009c7e186f70dba1b6c7948ab0927f0fcc01b8017002a004c01881bb00e224cc1d588ef0432201419286f711da1df43c88099802a005c0098957013223ac413883f0ca240e44a3493780e224cc01880370376005c00a801301aa0eac4778219069a0d4440283250dee176c16988151a9d24ae26f89278d1e17da491cd670a51247e07d86a50bf1244e331881a88cb1aa441840998b86249c06a834d06a20c946a7406f82360e2201ac82903fd00c60188071122624ca019cd0504d900c600b80150026255c80f883f128e00cc037891f03fe01c449981bb0062005c00a8013006a0a64130823d013101be00b8015002601c4499883f128e11940dd806f0882242c20683e907020c1411e8d3709060c841308099972623e2019c83f128e00540098017203e00cc01b81bb08ca026449184290882247c0ff873b165e23e2491c06d03de20fc00b8013002a23ec80f88fd03760e0c1c0811f1256247c49185c112bd24ae037840d07d2120c18282870641248e19281ff17c20a1c6054099907e251c0dd844b070603cc08d809888cb20fc0dd89471e720e0c079811501333b64495403380e224cc0198031002e0054009892308ca026449384af126e24ac2ec8621127e199c487895702ae03cc76c8fdc926f248c04c8927002e005400981bb126e0e0c08a88fb127f00cc01a893f1de934161869052927f01c48218932926f005c00a8013037610a42268947209220c21adc65d0bb102662e081bb013203cc79c8382813324fc0dd8fc1002e0054009846512560d6c8198947089a0e0419c88eb03761134491807120d206ec34686b51a0a02641348936927f005c00a801308ca24ac1ad807103763f547ec80f31b6e0dfc834893f128d41a641d871f0e8940ce00b8015002624fe669893e9fb3005c00a801303760e0c214844d128e2d9c49fc5c311d511961ad8923006e005c00a801308ca257c405893e9fab06ec0098f8387020e14360c44b023d119600a8013002e1b0447e846511de01c449984af1ede3a4406b80cf0f2a3f627b7c2191972201457e49138f223dba232c017002a) (ReplayFast.packedGroup 6 0x307e34990c2909b430c4d247158dd6211c20e8827083a1c544268c1f00ce42f41b1484d8efa1c544d080a7083a02a487f848307160e8c4cb83b7183e2634375894b013601a4483820b046e1bdc102880507d22d4c4cd8aa7085e3d543e48375109a2a8287fcc1f0e2a1074033846b06be42f605f80ee983f1c544d0841d0dd6211c05480a70772120c214835d06be082c0638c1f0156029475a86fb15f6267424f89b116e2269430a84f50a5136961dc8fb88e2b3084076841d18c21754375882921fe1c544d885c70b8a42f447482230406369472b8c668e2b1b5c3e18afb17361c643fe87fb1d2e121c17682c904ee0c642db84b30e2a22d287fcc21083a318437d820b217b17941b14c2181da26e40688c20999f1b5c37a4c618dd6211c60f40ed98c244144d08ccf0dd601a4033806b21fe44242e3910d1086442c3db80ed184242f461a510d8be213362e284cca17b1ef44da808b0112021c7968829078e204439c81c7217a266a885c843137a1e4488289a118420eec05480a722162ebc241510b908634bc4de5109a20a268430789a50d3231844ce8089010e022c42189bd18ae441e32b90e098c3318487fd0ff1361318688289a10c3202ac0528c6112fe1cdc4d283af078e14bc34c8997131a135468151059086440e81789bca2030e6475850ff8a0a43f642189bca1f71b5c38c50f98f0e1b6460d86f707e6082c1ae50f78cae335287ac203046d43ce3ca8bf2a1e317442e788e8a1df0a7414d8203047143b6743885ca1d71f2c40050e984e60a4a873c0c7069603a44ca50e5811601ac2e185c70b8a153457688e8a1c7198c3308abaa1c3170c71750df9296026c21c50dd906207042fc50db8ce2206a86cc66f0956176286bc0a7014a019c86ac15b02b202ec07850d38e061c2c146874aa1a318bc40b85330efa1dca867c20707e136363e58d8ca19b1e6440c82cb0ff9432e1d58d0e9ddb163c77650c984560d8a84fd09f0bb12f2624f8bc8a18f1e4462650bb905a310c3dc89b50eea152c85d50c58b9a03bc1b150c38b9238ba860c5810b1e1fea78cc7cb15413b262fb85f91296026c48386d7091e20b441887cb0f9207045508edb1e3203dc7644a978e6a2a5a85fc49d0a9a174447450bd8f721dd415b909ca1770adc47450b986c202ec67950b783c61b3a85ac0df02a10a261c48289070542c633b8870a15b17644d050a982f60fba84dc7870ded31f63cd881698a3198440b47538c5e1d4c4164c4d8cba205a5bdc66717d92da6191832518fa265a439cd4504d5135e32885da847f029c0528087214103465bd899d01a21a643ab40d1a1523b640798d611362135c39a8991189a42c45bd899d1296029c052809b0112021c483808b10e6031c0578153131a03ec026869916d2314445290ad109e3cb411f80d101aa21b472f89a1062e426c2f88bf3093e16cc74c509d8b8a4272628c69918a121ce34c90a91db203cc6b089b109ae1cd44c88c4d21621bac4a58089010e241c0458c4318a242b47968b79109e21cc05b8806a15b42b44cb423f862a08fc13f4b79864e2de2628ced901e635844d890a909ae1cd44c88c51189b029c0528c4c98a32dec4ce8d61136242a426b8b6921621cd44c88ed91296026c62880fb009a32543e5831510660be413f4c51932e03cc05380a518a22632858cd61136242a426b873513223b640798b7b133a252c05380a50136241c07e8103020226340ac8153018e42c434c875716d242cc55150b1872a42c2859c4350f9620ca858c089010e022c19683b916f23cb226bcd61136226b434c8b7b133a3b64418882d05fa1ee40e0894b01360224043890701161aac2fb8aa1192a135426b8f19132e42c43978f2d04c23e6c4c8884f07360864057832906993c664a5890702020dbc78c50b18d3242be76c90ad906210a4855c0f3168942a66b089b11bd71a6441687b91bd5429e27e8724a14b127c38150a397ee20b265ac0a7014a177406380d5196942860ad81590176049284fc49f1792205a84dc65121031a6462b4b7b8d3217e46b089b116f6426c39d8991014e02940799081189b0e2c1cf8c4ca10303cc4d8873b13221a644d680ab014e0294840898d02a6427c24f8aad0a51427e0638089010e022c2ee89a101d23cb410c9092a10303cc4d8873b13221a644d685030156029403580fd01f603dc4cb90a10a52427c26885f7090a26c44a5809b120e20b441887b90f921cbc11e9080a1431c845d58388a13f12ec289882d0f721cbc133909d8b8e23a284dc69901560294556852e96f735844d880ab014a1ccc29784d516f5426632885d8a12f070464a509585fa3eca14bc25b052d424e37c9091900a0d327d7c52f1f5e14c2847c085114e094268ec0a9014e3472846c44121160674554508b87460d7a844c7350f6d421e2108aaaa10b104c1f450838efe1d82840c4e711a6235c3968859041e0bbc13d493b870a24ec1c1507f804203ba83ec2b70ef141de1b0835d035241da83dc35d081f103c2088078a0f30d841ae87050e1206a42ba907785ca01e247bc85911ed41d634c882d0bee16342734e9585de3a52598c739166141ce40b881b0f2e0ff45f950718efe2fa2837c5d10b9e256a836c577035a01e2835c19b02fd37fe31c862f037a06346ff506984be1c9a829c5b10d9a1b3c2d581911579)) (q (ReplayFast.packedGroup 6 0x2f52627c0ed135a0924627898d0726013442189bd1e521df4385820b04f9313e1e0884113821f0c4178aa71a392f565ea8eb1045609b449d8c4f19ee0d7a758ccf32172007c49d4d1d885234744cd41c79322022c04480871e5a44044cb8eb101aa013409980f310820ebc5c881c7133544061c69100a22f3ca44de5113a2261df488889bd0f0226d43cc87970b6e140c88889bd01da26b43858c1f1382445c3ba8205126d445e07689ad0e1620243ed874b044a24da60fc089010e022c60f8f19a002252c04d890719961b4c4168abb20363c62888c5f3198203b44d680890116204c41f91151dd2444420e840d0fe2266c39a8104a22b20fc4e08089010e022c4da8c1f1885444e2db85f319823ca43fd89bd0f7244444da87bd17e1444607689ad011201a43d087751dd21c2c102840d0571443e3dc80ed135a1c0c385873312de26c43ba8c7ea21b03b44d687030e161d04146862121ad442e0798ed897bb03b44d680a9014a1cd45ee510987f20d2a883c0d5071e0d2a882c42709053c2603380f1014e029404390d71e12054287fc69d1751439e07483bd06c10a5e07689ad0e6a02a40528225052d43861189097876e0d7284ac3c91021412e16782cb04f540d626a80ed135a252c05580a50136241c26f899d098e14a430d898d188a03f434d837706f22014196832f212a1c62794cb87102d3c2630b81249d9303cc19c4e93840a08da689c413104d2c16582852899bb111c68e4c61856e1dd2610c2590701307600f80f0982f0ef430d80e91b153046280852881db03b44de8c8501da26f45c3c089010e022c333865721c22682076c0ed17e12da600f820319e524de2e685cb11d123de1918376908f113486547b38dba07cc37b475f91ee1f6238ac44d17ad03b60458089010e1c5479687b31322211c4de80ed100a1e447f040ed920e026c07689b90116022404387151e5a1d7c4c6839d108e26f47cf8d530f66264479488651f3608644a5834d100e032482548478dd6211c66e80ed1372022c04480870e2a3cb441487b3038e266c4c882190ebe26341ce894b120e103449b834d18b6031c06489a118c2209c7f08e930be21b6c76d85c111a62694313850320e924de0458089010e1c5479688290f66071c4cd840d132220146308fe0908f022c04480870e2a3cb441487b3038e266c4c886eb18da1df428289bd108e212620688268f67022c04480870e2a3cb43d983251a2e03b44dc87b320021d7c4c6808b0112021c38a8f2d073a2ff4566832504ea252c04d89b11092265c2178dc7154e0dd46fa869318e62a8464a888b114a3c7449b484981da26e43d99001159a022c04480870e2a3cb4192875f131a0e74375894b0152029404d8069120e0eac5ee8c170e76082c11c899d069a3f340f88f5501922a8a3d9c99b0f6603b441488448f6709d40458089010e1c5479680ed13721d7c4c6839d0dd601a40358847081a21e44cb832320822da406a89a118c2209c43d87b3170e1ff44248c0b84360b2c1a44b878f7243925b4c08b0112021c38a8f2d064603b44dc875f131a0e74820894b0136241c1a6834b0436318443d88490ffa200c6398de9192a06440cc885f206921264a5809b1aee212243dc5af0f921fea43cc0a9014e0eac22084828ebf022c04480870e2a3cb43af8879134a2da44d0812701da26e44a5809b120e302c4cb839116a621ec1e1899104320d3406b80cf100e3b6c4418893020e079c7c28b87154121ee07689b90116022404387151e5a0e443af8879134a2da405480a7014a21ec105821913220a4c11e837306ee10a407984831a260542605c879134a1c5407688290dd602a405380a500d2019c1d68c53022a054430a8b9101e2266c00f81ff0472305c3a2829c96d32da41918f23132d21e64d0808b0112021c38a8f2d0d3217e45b8882d16d621e41b781c105fa0c9486f48798d32022c04480870e2a3cb476488068ebf022c04480870e2a3cb407689b90dd602a405280691842184430d89a5133a1a643ab8c0b0ebe0e2c1c8839b132e2644608887903e21b7411c8c17052626c411e8c1c98233c2c77e8be3017226c40798b5490f303b44dc808b0112021c38a8f2d0ebe0e6c1c58c210c22269434c861b133a1d5c093894b120e2ad4396885b009e3c6c43c89bd16e2252c05480a7013610a479a8c11090521e60458089010e1c54796809b120e3e7c702475f8116022404387151e5a308430889a50d32186c4ce87571816175409388791e121d7c4cb4c0b8d32252c04d890706520c9c5b8882d16d617e442782fd212d1d7e34c808b0112021c38a8f2d10521bac05480a70ebe439c4c881c70432266c1a4844118151d7e0458089010e3cb44a58069120e082c11c8349069a07c40ca875ea1cf02a40528c17052626c411e8b929e1321e40458089010e1c5479680ed137202a405380a5064621ec105821913220a4c11e837306ee10a4079848302a20fcc873487b864602a405380a51dea0d341f980c70906323c0a84879984218444d2869901da26e430d899d0eae1754093808b0112021c38a8f2d1296026c48383c3075a26444cb821906463bd41a681951e16036c43c887b156a09041b98435086e3c2238ad0ff13421c544de8089010e022c88391049f3b0fec7ce51058e2a32144de510388523d7a87fc7152205) (ReplayFast.packedGroup 6 0x1a3c4e08e2f107e26f4794877d18121d044c88395132e42ec6664c0981da26b4382822b21e1265607689ad020a26544ce423f81da26b4082899d047e2656421873d096d08fe07689ad020a267405380a5132a1d0439989911362307c11f85c1134220fc4de90bb132e0924604898d0c2a0ee40ac8cdd01e6266c795c32b06ed302679487990f2e199c7958e3718b21b8460485da9e573ca43cc86671296026c48387c50f8e1fcc36686d503720794795423f932a03b44d68105133a1ccc4d8808900d2269481a87b90f7626d44388775047e131c385822b21ca0ae211fc9a5206a1ee44ca80ed135a04144ce8c1f0e6626c43dd89b510e21dd43e387c50e8226444a5809b120e268485d8997049208fc1dc898d188a03f434d85fb06ee325427087111fe508fe07689ad020a2674044806919ba0ae4115896b0e16148411f5035932a03b44d68105133a307c39989b10e8226444a5809b120e38dc81a89a12176265c1248c590e3a20147de84e306ee0dcc0e080fd192a263421583b919ba266a85dc0a9014e0e8c858c44d107e120c83389bca06b265407689ad020a267460f873313621d044c88089098e20fc4de8f290efa1c2c115826d1c0a265c7b0c3a31e3311341c04e05849240d438e4c1f81da26b4082899d0e6626c44e087c3183e315661a89a4983f021c044808b136227043e18c54932b26e4082899d01da26b460f89a51e3227040688f61098e12f44d08e050c4a23a41dc822b13293d8660f89a50d3203b44d6870310e2310c4da4f19907e12de25b89bc9c0b26e44d280a7014a034431283b901be442c0a84c1f983e127c2e089a10112021c04585c91c5e194c2ec4c1f820a267405580a5183d34761958b0c98ff10bc6fa4c4f818e0d7a60fc5310bfe14aa25bcf290efa04144ce80ed135a1c0c25b84c713412bde3be887118fe1ff24cac0ed135a1c247b08360896f03b44d68f290cce12da4b5c01f045633ca426c4970b82132a0e3c3f31de90416034806b020a313c08281c7136a43f4146c7811e51071e0e3884d132a01ac28184cb0116022414687f101da26b4045896a851b071c0358503132a132c07689ad020a1cc438285c701da26b439888e90b820a324cac497038d21364208105838e127c07689ad0116041442689bd1e521df44ca85b70f0226d428485c1134a137c4d887db12d7170c4b54995909a26f44d0866715c6071a426c83f020b04144e0483d9c9a391226cc6930cae1b32082c105132a16dc14b84d9137a3ca43cb87991e321a6460f89a489b303b44d6841d1dd22bda14bc651121e3302082c33509b226f441f89c1109a071c281808900d201ac57b883d0f721f0c3ba8a9f1362132c8588827081a266c15c8297020920f64de883f13820224043808b10792bde4da9115186e2692426c77d10e239d44da44d993723474794877d038e140c045806b0f0226d426c87b90ee62a7c26585c30a9913662db81c7093e3ca43c089b50a12143c3cc87970136241c4268c57102a19b43338e0510d2215c55d8801113e22d443f885d09b20c641cd8e9904f20d241a8832901b521367948781136a1e643cb85b71002354c2db81c7093e14242c5850f1296026c0448087120e022c4348bf31576227c42e84d910da1a5434d884c89b3135407689ad062a0bb44c8804f073a13644d8873515ed1366076894b120e136438c88050dc6087c55a909d81920d3268ecf291296026c48389c11aa616dc3cb879920023c645f9869f10da3a548754ca38eea0adc49b4c559952430a41ecc35195221320e3c1c701da26b4034806b221a1c0a146c08b0046080c27e872a838f03b44d681c7134a0a344dc87311362137c41e8d1d0e1608ac2fb8089010e022c34790f11c5d313e43888430f6920f614689b9038e269407689ad0e6226c462789c100d201ac62a870b10e220f43da4c5581da26b439f89910e6226c426f894b013601a448386ff12de08d41018bb90bee17ec4da86970d3603cc3ba87b90e2e1c7437082491cd6265c07b8c5507090a360e389a50a0603b44d68089010e01a40458809051a1cd488986ff220a26d485f89c10d320344310909d1e5a08d402e801f133641f485d8ca2a13b03b44d6822b213942fe045806b0fb61dd43b98205217d44164d291050f02445e4de8bf1986e2fc2882cf29220a26f2889c0ed135a01a4035870b221b1df443889b50f6a441673a8bf0851b071c4d280ed135a26c41468bb9136a1c2c438c0ed135a1df43d09116851b2024281874b1362071c4d280ed135a08c4142828d10e2441462789c0a20b022c04480871e5a0e444cb80a9014e01a40339101907e1134784910490e3071c4d289b109be16dc0458089010e03b44d688090a061d2c1188f2d0a1a2ee44da828d050a1bfc1058c4f138221c44cb8f0913362c047e04f0988ae0e02438c08b0112021c79688090152029c77a832307e60d3443889bd1602266c223848290e303b44d68ee90ca221c433b86d5221a04bc4c64c4f8d322f8a5eac115074e0e120e3c5f301da26b404480870116444c4dc873f0e6217044c889a117aa3cb488081c7011602240438f2d06460d9c6278d1d8efa3ca487e4c4f811602240438f2d134203b44d6806915921c2c00f820b18b626341e38f08838f17cc0e34bd58b8226c44c880ed135a022462789970752))))) (q (q (q (ReplayFast.packedGroup 6 0x26361c78cd68fd71e2c61d47e980ce067403c46878fd2025c3f546838d0601d4343498b9c623a0a4a5c8051fe524de13a81fe920700b44814909805a2422483c0411f650176414805c91d300fc7354879813e3242438c07d1da9214e49a8e728f071b64841470d891a385a248c4911c45160e2d18dd4896f1b7c61c44278db241c2163c0a31acd0a5e0208f88851b1f6c397423f87563fe2100c4891f45050e1638200820b0c1476840ed840a353a068c0c11f1502ae29685930a6102a6033801b0032007447c40a796ea026a052c0c110a5026e0338019003a006c5bb408b93e60984541408980ce2e22043c01b1d4501ae5498ed914cd01a61da8f5a80cf019c4ca89b880cf04144ce80ed135a01a4035806713221d0404389a10b8202ac5f889a4810f03b44d68105133a019c4c8874101160224043823f1e5a02a405285d5013626f4053838b07220e7441f829b132e26344e0826121ae26c430a87c318a9029e07689ad020a267403389910e82026c4de808b0112021c11f8f2d015202940688651051a029c105829d0e120f0c24f8bfb1319029e0458089010e08fc7968997064603b44d68105133a1754053834d0692316c06383f3131a3ba41e190d7107e26d456c89c10f7a050c417428d813626f404380890116034432880ed135a04144ce8741047e3cb405480a517ba0eac4d8883f053a0a6c4e0820b047a1f0c6028719136a3e9c1f98ee881a303b44d68105133a1d0404d89bd01160224043823f1e5a252c05480a5120e03444cb8bdd075626c441f829d05362704105823d0f86301438c871d136a3e9c710887107e60a5c41340d181da26b4082899d0e82022c0448087047e3cb405480a501a2082c14e87090786127c663898c81a3022c0448087047e3cb41918105133a02a405380d1069a0d244c680c707e60f0c56c8c8f0905026e07689ad020a26743a0808b0112021c11f8f2d0152029c0528f290cce1df404d828d132e0c8c213898d07860a7414d820b047a0d340638cef15b1109e0458089010e08fc79680ed135a035462d85e10416127c386428d81160224043823f1e5a32244cd8c8710f1026e333808b0112021c11f8f2d1912266c6438bee80cf019c04d84b681a3022c0448087047e2fac79640ab820a26740768ba11359026e13a809b133620fc11f81fe813720fc4e0840d079603b44d6806701160224082899d013602ac4da87ef186e01f44d240ab81da26b4082899d10e23ba43818ca70ca2127c856409b9382019c13a823f01da26b4044808b13621fc404d89b510e21e0a04dc7c30dbe310c4178c0518b2400434f824721bd019e0458089047e09d4082899d01da26b44a5809b120e1ccc4d8806713821fc40ff87c3133603444de840d0156269466085c11dd2209c4d089b50efa2bdc36f8c43180a1fec43d8761062a1a7c14683171bd10a360458089010e08fc796894b0136241c06b86690bba3aec2448e6a81a33ca41468c350efa26d465189a4815703b44d68105133a08fc61b80d1136a1484438898a80cf3f0407689ad020a26740458089010e08fc796839b0e6626c40338427132e0c8c124837706e60704414894b0136241c794879901561e5c6b68e3718b21c743708d5300ca219455d88d71f7a22fc27280830879109e07689ad020a267404480870e6609d422683ad107e26f414680ab136a266c23a83e9056e09b41c48cb7126e047a055c08b0112021c11f8f2d170e3222033c0ed135a04144ce873304ea08fc05480a7011201a403380ab04da160c2139101132d109e2c180ed135a04144ce808b0112021c11f8f2d07361ccc4d8894b0152029c052809b00d2019c483824906460ddc1b980f30852070424183f3107e0d2c1a489bd084e031c0578215041a3ca41e581510f2e35b44c68c59175a1b84558458381da26b4082899d047e1ccc4d88275101227040ff87c3133632f405480a70b06120a055c0ed135a04144ce808b0112021c11f8f2d07361ccc4d88275003e008c47480ab1342131c2e089a5023e30247028997182226d41469116982303b44d688710e16080c1c24c0981da26b4082899d098e1ccc4d8823f0f7626d4438910e8157263407689ad020a267439980ab01160224043823f1e5a03542ee849f222226f43338bea815717540458089010e08fc7968809020a267405580a50a02189408f8c6b196923a6011801f010e08fc082899d0152029c052806711d2268407890d702a218540798125134a3b6485889c091d304144ce80ed135a02ac052808b098e170430d8c10847f314c4c880ed135a307c4d28c09047e08ac6668c47216908fe81a8995137208fc6298991072a265c1c58105133a03b44d6808911d212f466e873304da42ec78c89c0a17703b44d68105133a1ccc4d88c531322307c4d28c0918c942d607689ad020a267439989b1132a26e411f8c5313220e544cb8c1f134a30245ce8c651381337607689ad19ba1c0a81ac995137208fc6298991073e26341ca89970716029c052810d216933766298991183e2694034806b17e321c44da8bf10f69333611f838b01da26b4034806b06ba1c1420e88710f69314e11f838b020a267407689ad0152029411887410539307e4ca89b9047e04144ce8395073e265c4c6861518a530264ca89b9047e04144ce80ed135a0224043808b0d32) (q (ReplayFast.packedGroup 6 0x32141f9877d1402297c2f5c22b0e1617ac1b14ddd80ae14a23e9c2b30035060e2e085c314ba1f4c0c1841d1bc60d8c2f48827107e2aac5348e4f14c5060e2e087d31bba297c2e18d210b8e17140128a011d060e741cd8391139e27a450b8da304b22f5c104844d053e29a470c8a63055a33dc2378cfd104e060c5554e838b8234845158ddd14be170c52e85c70b8a00948588a01064a07c44d1896d132e017440386d71d06298450b825b21fa2f5a3e9d0f70b82348451585c70b8a00943e98cfd04423d8a3e9c5c121ee280410585c314ba348451589a312da24a488090f1104e1df441f8df714d221ec6708e03168e0fd41e887d2a1e3280410590f0a203170487b8a010b8e171401282030b8629741cd839113d2285c5eb844d14d243f62148b46a1ef082c2e085c70b8a00942e1822719fa20fc20e8a69104e37dc3be85c11bba297c6908a2b0dee1b645318dc71556285c1d18de6a1cb089c21183629bbb17046908a2b0b8e171401290e51bb943c61f98ce0a1cb08ac500822500ba42c26eec5c11a4228ac8118a01064a377487287a114c643c45868a60a1e317046ee90e50f5a408c6908a2b0b8e171401290d70412096c4f489972161435e10390d70579439641385e70e15435e04b8ddb218b1cbc393873309f93776210841f1bb942ee13382590e95408e8118423084a3772811c3631bc617a45af88269c930fbc0e9817e9c13110c00d4de381d60d8a690c5c12046297c2e385c5004a170c4d1896d125234848628a6721ae38243be8819102e0fcc0cc90e50e1243dc85d80750f46298c87882b1088e0fac0bf8de3012a06c441d87ed0f721cd439989e91c9228f285dc7b5056e42ea87bc073055643c61f483ef08b605fa872c5c10b8e171401284c9088e0fa415b82ab0f6938262e185c70b821714012902314be34848628a6721ae29743858705098e132440484471c1229843a58b2d14024394875c40b081201e2872c3e91a8a0adc5eb8a63142e437e1918b0c9c131c3c6bc8a631c12318286bc20b040608141158a01088e0fa41f883f3081605fc77a81d10712285a862c83f1a41430e39980a6a17f209c856c417082a01e2690c5c114d2348453190799cae310a6eec07916be3772690c5c114d2170c52e902314be41e42e385c5004a268c4b68929056e3484214882f16fa20c43dc87c30f961aa4576877514c221b43be8fbf0f421e8c0c28a671a9e206440b872f0cc208f412d8bf3209627a2690c025056e0fa41f88d2107e6067c0bf8fbf012a024c0e8907d0fe2119c685870b142e082c1158ef51401408e2e090ad204642fc1f9840d1a5a299a85fc5c114d2440c1f450238b8242b485f902314cd42fe856879110320fcc85dc44707d142d63be88d0a15b17042e385c5004a170c52e82b714c642b487b8a66a15b170485690b1907e29a2856c5c10b8e171401282b714c61ef4843509b9fba0d8a843c8291cae20b283dc7e51076167c39750798b8241ec50b839120f2280283dc38b0b82171c2e2802520f628041cd89e904b2420a83dc38b0b82171c2e2802520f6420e2208380a0f70e2c1018876a0f30e2c1cb89cf080e3ee283bc17f00f2074c20a907185560fa2033c067210d41b6033906ca0b7019c83b503580ce41ea7ffc06720f13ec60338fb096bf019c5af4fbf80ce3efa7d0c0671f4137b60338dec8037019c00d401980ce006200ec067003933f60338cfc9a43019c6904b3b80ce2cea562c06715892bbe0338aee80af019c02b405980ce0162573c06715cd01e603380789583019c5604aab80ce2aaa561c06715853fe6169902c9fe7086c57d82d306913f0627987289f67019c0438019003a006c02487289f47019c33c867500f13e2e2e285c71f130d84111804480270e9c0094f7b8db2426a794c2e104713c661f88f15833e05fa789c067003a3c4a76ac06719fa1ed2768c06704623ea4384857520ed04762e6811c881f019c207401380ce004c7dc4ea385ca0b8c1b24e83954e1f0c7aa8dc70b1e10bc1958df5208e416a739c0e507720d7a735c6990cce30d46a986cf17d63acc418901b05fa21e2711c0670e6e14ac293861f00ad385e0338aab0ee93816033801d1e2926f603383850e5626f43934d8583b636122d5c4dd0b5614326f8c30d04d537a63bc877306120ae26eac0670036006400e88ec9acf0c1c15c4d4f8b3212642a64cef8046151c15d416195761cb4066816101712c5639d8b1499bb04641c44cd7844a376a666c021023d33063f3883a97c307445f04cb78e661c9a65ac39713f132ae3e387fc99470924126821c99233eac43a8bf2837f18dc31781bf1ffd323e217832b06f531ae085808c98ab09745eb4c5384b60a6261dc2690e4d30e61d78380983f27ec19589f898231a3c3664c09945e08644f14bf180e61a2a5f7c791145d2f86060817c97bb12bc6554bc780ce00647bd4519821e03c40ad45158a2a14642bc45918b2215942dd4bad84ba0e025c4c30f0fd92e1e033801b003a00644ab4b758a022bde296852f0ada13424e0c77d0ee636ca4dec1d715cd26e61058b72936b015414e49b1861a021e0338086935b019c35d8df1003600648198047008a0e224d2cd49102d26861958bc6933b1e44636499b866a24da4cbc275006926561ce8be080bb0cd402e49918b824312438c73110e1) (ReplayFast.packedGroup 6 0x1b6466151f7906247828fac20b0525475605e91d4a3e7173c2e8808ea3e336cc40c44d38a3e15b426951e58a26124c26743e38b860f8a8f0ca7f15962a3241ccdb323ca29f21f1c3e3004620e48f0870123d647bc00d817903b6193c6738545056e132c3ba87330fe147be18591ed856208228f5c45908b6006a8f0c83907c62f7c8f081db1c1147963bf8a8aa3c3193c0bc8e08a3bb29dc7158a7890730f8c8f085130a42127c41c87010e6613148ee8ce723be006c0ed91df0036075c214860b23ca473c8cd91e9906220bc8f3c7c3235147968ef84510035478e51a8a29132a27228efc30f060e1dd28dcc9f71522283c1cd89f7150e2b3c512483987c647842898023093e13445ef91df00ea477400d830f0ee620e46ec820b085233a437c91b914fd20e600f817d1072193a8f0c023099e132c380856723bb47748efc1db03a6193a8eec01b01120c1c10451db88be117400d51d9976e07fc51c91d7945e141451851d5833a05f28e8c73f03fe46fe5138a2b14622ee45194bb783fe28da1f1c5c307c51abe1928bb687c7025c0118429093e46fc38083e30a6614fc2a484cb0e661d0435785c923a1474e1928b0c8d5f20fc35751cb82ae05640d180f08d5f113413886af2385471e52a86df14a51abe104829f0d5d470e54589f514462a148d1c7bb21771b7c62c46afa07a295452986df0f021d9a1f1d1bf0e020f8c04b80950046007c8e18461238e42ec7ab807502fa193c34686af0b461dcc421873d234a10a48d150bb87c646fc04a8097238611843808429093e472c35785a30ee642ec26291d1a33a473e59d8826a39b44348e2c3a306b942ee01184cb217647128e5c095003e193c0be819f2393209c42251c78e02025c0118d410e66099c26591c5841201dc15e51c3a37e1c041f18097012a008c00f86b5237605f403a80730996144c28f87330e8216943f082bd0412113413851c18cce29428dfc3e3012a2f7c00f802309a201d40be91bb0852127c32786af0b461dcc8ce91bd88d2209a8ddc6b50c9d46e6674882f0df246de53c87cd14ed46d65248be314cd466e8cd8a92a3672a144bc8a53140e39ac53051b186c63e3c07751af877e42c28d2d1a5149146b6549869914cd46ae34c8a5ea3531a6453051a793ee29fc543899d141d46965338a8b17722a128d1c831208b292c8228a5aa3432924533919f97c62a126e9cdd313ad228654588a114f933a66748a790dbe29da1f1c5c3088e10a424f83e30d5e166c83e88492339464e5338a2307cf31144ed43e3a326111c214849f07c617241f385130a3e1ccc8bf8549233b46745498a67186e2a2a8ced18316e2466e81e8a5aa2ff41f434385a487cf172438084470046132c8bf856720fa193c34383e70e3e08228ccc69914c9465e36c8fe0a32b0c7c17351938b86127c5ef907d109246368c69188a3232a2c64e8a7ca31f0d741b183bd01dd463681e9186a3171b6437c518995162b2c53e518794a22b2c52a51859ece279a8c1d03d14990f8e1f1853f217d0f8e32783e3104d46065098a1f19ea28728bfc7010046132c2b3856d0c9e16941f384ff0e4208227c9c38b07220e148194e8d9f26201c21a8e8ca2fb2a941b9517b8a0a23d28bcc1d703a20fc28bbc1d1018204928bac15b157e016a8b9c42b085a2a820e1c231076e0d9209ac1e30d9e070c09a5171848e1f3c38c513f803644fa8b7c7910ded444603c910d222145b61118c52a2d71c94397873504d545a63ed8b8aa2cf1cd48b2c22515e1458e118873515e12f263fd8bc90a1145861168364887f0214461843ea2bf063c43c4e3f8e6a1c9a0b1c1631c7d4576185826aa2b72f7c29551598d761ae404351579aa61f44753514b83aa0fc46c282d9057545164fa8dc39b86276a898d1310d7220e441a89ad0c1309a41c491450c123762898c5cd226220ec8a58d0b0b96011c1c4513188ba117c41b91310136172c048515586fe1cba8a9c88902d145461fc8d64a29b0ec48a6514f863a0a4a7e0c7e51f81453622f8111070d452e08d911ca28b01bc1c48cdd223a4514022406f88be01ba8a4c9b10e55451e08d844b071144ce27d844b089244ca8a2c4f90e5d2d561d58b54a28711041f55141937a432a89fc019003a253a89ec44b01120e8c2248bc7070944ce00d9132a277032c48151398fbe1f745e3489d913a219289bc11b08be342c2e585cd011944d61d28d0ea26713e427d8019009144c6133801b0fca3662897c01d0032006c012512d874a2d52895c7e1107544a61d28baca24f33cc077912580e608da891c39f009a04ca659c39f1965448616e8320a23f08ac1b0511d8fca1f9c5e3511b80b618840ab51198466416c385511788ae20ea88aca29142a294c0dd89e6a2270eb45c8511181ca0d7a887c65d0c6d443620d841900f144163bd82db0209440e2e785d111f1440620a8d80a1ef3e0c12c80469823194c60850f1844a1c227b6c5c10b8e17140128f6d085e285c214818314ca0ebc1c0826714c2170c41490e39bee3192858c22306b93db62e085c3168e2972729c7271ca61caa7b1c77d180d3a0e115870a9bc70f4c3b14d219eaa34846f186a78f921a9a6f1c4331c023db443690729a433d54700883116fa1aa44368aa121c641ca0c1c5c10306299c2e18a5d1a4228ac2e385c5004a195c58f88d11912))) (q (q (ReplayFast.packedGroup 6 0x25ac06381590bba012c5998a3aa58740f44ff50d78d6e024c04a87010b8617242e8883b011a1fb4399871f0996082403b90d69b4f170c6d352c19426287450f8bb9142d482e1438482a3ab20d494851bd94262f8c50e4da782a60f8c24f85d11b4e40948de87e3250247ca8dec01b2379369e2e485d10e02127c6d3868d0d6a4804905801b1bb637648ea87412582299c8e185f901e64afa960d1830bf203cc95f903d248d4afe1318388a3ab469481e8a53149a2f8c51d4da78ba21c0424f883b0f72339c32791d502fa01d403984cb24361ccc95987ed057a47e4104823d1b4e4af654292bb96c62a2a6d3cd73207a369c51452b39bb647ca958c667149949b690f9229255a006a905c6b52416255a6d3c3f913fd054e0a9926d0b86174441384d1099e2f7c1f980750a42148c9598095012602346d387730ef2081c95887f1083a11d423d8cf70e7603c40ad8c1f03fe478c4fd52b9913a087295bc5dd032e17626d3c15324da17442e184d100ea133c29085230b92127c41f8827083a11d423d80f102b6369c39d90f719d24ad660f8806a567170c268807700ea2f7c2e8815324da4acc3b98779255e37a2959c1530b862f7c93685d109a201d40be864f0d1a133c29088270b92127c958841d08ea11ec6d380f11b1643dc8fb52b1907e054a94fc32b14414a4604d8dd916ed4a1e0808906a4ff289462289dca41f483c5085207817601128fbd1e123ee49fc2179206a4ff286c5658a1e9b4f209c20e928682a70f8c24f92910b86174457a84d1099e2f7c03a80770a42148c3b98779255a37a410392af012a03b414f85d10b8649fc3a387f10d6e193c0ae81c903a205dc0a980f101de0edc0ac415382a64a4c60f92a11b4e4a7c8e086671c514a4e1db8360a4ff1ee42e485c30fb61cec94992b124fe05dc32752b1a33620b4954882f24e61e4464286c70ff54abe0be87d30b46193a956c77306121de2955c391073a271a954ca2f154e286a953c7c3254b28c46e38a1ca2f700645c380a9003645ec89f52a380322e1c054801b191a23d2950ca59141a2fec4ed529f9b4e470437a8bef102a0f7a94ec3c302ad4a6e04987f09b4f369c94ccc85145d4a5e3c88ffaa52b34a46a086b7106a0a343ba830501354a4e5db81ff145e30245f786faa523127c9475237907248da947c5c323194a3681e8a54a51708b41ae52898a0a286a91bd23711421bd48e04ce78b3a339a943c1ff240d4a162fc80fd14454a0e1fc83dea5031f4c3ba4ceb855a1de20bbc1d102ee0e24103808c998f295c3338cc6983f33ac60f527f87120e041d38db6a4fb0e0c1c0804504c62f1a93dc42f142949e627085f6a4ef2154512527584d20e22939ca37085e288a938cbe1051149be10c8a0ca4db19dc57a526b94a247042ec52698f861ef4540523d87760d7a1f1c5cf07c5461e2ec91869d53286c1c88a049b231a64531463b9d52297a1f1c5c307c5105635a87e11b210f8e1f1863b15ea2f3c399923d082949968ef82af233b1dd43bc85490fe1105624f85c90ba2190c320841523be41f43b980910fe110563288429233a2b1420a83ef24c70aac931525f8f02287a91ec4470c7548ee15786410ef118ee2e7925f0c7648ec8ef870107c615cc24f85c30c822f3c3b987330e821fc4932923ca42f485c534463d8c7a1dcc2d187f0a4cf010c14952658ca2473492852638bb2257a930ca351912282a92fc63b07c6190441b87729a3b0e54567463b87c618ec68e525d98ae28ea909d25d2426205a905c08f241534762e78d1ca4bb322492dcbed141149661b1835d074e03ba92bc3b906b9331e52b89d9198e282a92ac1ab035a0d8a68ec5c31a3948f604a923ca4a728ac07e89c8a49744340e14d1da4761c041f185730ca2127c5e78f570a26147c39987412496347459d846b06ba49460ff924d8bb228a268ec573085249342358d1d237344341ae4d1d9a3a46e2926c573249a06ac345524d8d0e112422586412499493e5148a5b00ba27fa926cef70b4a3754796805d227d492e328844d093e49262ec924794aa294c922c9e723462852921c3a706c1490664288f4a477170c91d523fa21a0d7a91ec09708c148de41c9236a4770f8c2e78af4a473176452c5237902e228291ac40f06c548ce39b87f0a417006400e920aa46317440465229a43e48a4265522f9472283c192834aa45b29ec5488a8f0a0a2a0a915ca1b072e274a914c0771bd1489e4ad894d11de468c47c51bda4162e1a1f1d1bd07c548965468a4b150e2ee45344cc99516288c5428cc913e935ce40d86671ae5488e5468a93149633d45434d1d9a3a33ac02e8a33161a28c268ec9fb13f2282468e8a06a2a328e48a88a92a37328e4512832b23712d661d78b58a3a317248e852218fde026a76ecedd141d487e2b38495099548768e683a30ace0d848ea864ea43328d4548805d141545465469151141d0f8e1f185c32431392e50b8e4b13d1486e8868362a433173c2e8895712be127c81e5217945601745005215805224328a2d1451491484e3c08a32a4231e04546520f945631144e4520d92ae482e81e895ea41307fc51c4b1b96362472604cc0913f5481e5198acb145d48165128391141d480e1d18982a403144c8ffc49309f947f63c39196a3f70ef41af51f98b9e17440484cc394fe296c5468a4b1526) (ReplayFast.packedGroup 6 0x460e6979182a31b21041f250718b860f9485f85d10b92054c1f1873f0e7a487c838907d0ee6011c48080452206009447787b90712137c83782490e3941c61f2884307ca170c85f873d093e21042e485c3244641c46b092eea3070fac6a2864922fe47b285fc7310e6e133a1f2c15310920f92673d26f13e90f9667385c307ca47945ef84d30ba2054c24f90bf244e463285fc5c317be174424f90bf20fa4ab420a91baa17f127c67485c3246d339e0a9884907ca170c0bb84cf0e762f7c2e88153093e4a3c83e88fd11ea255c4778be18f223a42323ca7d13ea28348cb8a8a8a27023c048808d24410f962e885c3093e191c90685130c8e170c399921f0e02054c1f1907d108a2f841f28d4520f647b21f2c3e507e20824324871f1075144e32385d10b86127c90685c90b86191c289921f02a6127c83e8ce6a0e3293491285d899cf4a349639183207a294c5dc8a3a8c8f21240a9451fa37a285a289c5c302a6131485f870102a60f8c289851f0e8213142e8849f241a127c323919b19ce41f496a90710d1a4bc2838c64f22fe05e497a4ce78c9a0b661f583f105b2102c03c464799ce191c324907d07d60f941f84ce791aa339c327817300f210248384ce799ce4a563269263856e0fc26aec40f1aba48d20bbc5c302ed148e2038da482ef054c1f1849f02ee19442b98af5081e1c041f483eb06c605ec93187e8829b0d8c0a6835c82ef054c1f185d11a26127c29184d1099e01d494a87372546101c1f4820502ed4b3e3338a5497c305e435b8be0a52b054c68988450a464b3c0a98d1309a201d48f283e30ba2127c94a883924d646c410586faa5f330d453152f58036098c8f6526ba4d629f2967c52309a201d40a98d130ba2127c3a392a3044617448d852a3811e02448ddc08d2545148e0a9870118f2148a1f2c3e505622f848dd92cea56347cc15d45238e02054c2e885230e664ac28f6d1ed00354b3e35b801aa563132c03a91b0a55f19241f851b1880e46c2291c15307c617442918b2d0e95489e83e8091243b1dcc95687f08a471c043a084c5081e48d41f483eb02e61fa492c82af0556489a0a9c1531086148a8eed2dd023d36ee04b8dbaa3af0cac957517b811e0244046917a9993141451745238b86148a646c2690701148e8e892b102a6133c3a1873723b2054c8e884cf0e6e1d0c291852109a22bd495883e3093e01dc5ef921d07763234664835d041608dc10287792312475c67486f9143610bc8ee4cc987e64b3c41c881919914b3e1dd92ad0ef217242e880ed25f233ca646ca7f15263234543521d87762f7c24f8b611f2e4b7487a921d25ea0d746de83f30ee647c48c451d1a3a2210c0a951d18b864742966c7c30e394abe1c98ad2a3a3054c39e87310e024ac47ab8bcf255e01d439e8bcf23a21cf490f873f00b61cc438083bb259a0d842e485d101de4b3c40592f9877611ec85092dd02b14b3e6d1921d0d1a3d9491151d18e621cf48e852cd8ba205da958c84102a549463b88a52a44b4ac453347718cce2a120bbc36306ba0f04077415382a61c040bb87710cee2f3c3998741259a19dc328849f24a219dc2b98651093e4892966c83f0ee14b0e3e3886ca4e32fb44a65225a49a473490d80c70bc2296c5298e8114291dc60bb81530b8615cc380849f0d161944926923919124954961417782a61dc4967882702ee489439a841d241249b60ff92e10f7a20b434c85c9145548963b8817702a64b3c41383e30b864be490f84cb00ea478c2e492690e9646fc416868d24e2193a8f1c5c9244905de9668d4102a61cd43b892cf104e4be41f983e3239e107420f842108ea159c2648de902ee49b40ff801f183e4b744fd80f10b92446c8f152cd82a61dc49678827259a4be62628b3aa5ef03f472a52f59cc63ac2979c381027a0e220bec64f0ba205f2978c82d251a1f34977ca85207a294a946d28d15154bb60438bc7070d4bae3c087fc88e30d842388362a5d3373c6218a32a5cf20b496fcaa725bd4b965468a8713ee468c51252e38f02275a970ca3300ba2822060c0c100894b0651b8667145146fe93492c1154e46fa96ec1d925b94b7e34c8a16a333466454852dd83a2193a96dc3f31ae54b661f98d64a5af4a9c41652d5a38617248cd9183063749a461a42a985520c6c1735229808a011c01841779a82487c914926d0ef2342c0bb81d90c9d40ee2a4903aa5a71a6451552d1874a0d72967c77110894b362e192afa43e132c91487730ef24ab403a801f255e02543f852cb8ef237a41038bd6993f49f464f8cc6a5930f7c86bc3db037a05aa3b8c83f0ee13c065308c4513a9369e5318c4513ad331e1c48087257e011a5f0c83b19ce193a166c801059a1fea3b8c15307c6369c35b90d71a52170c2e485d110761dc40464b3387be0f7417a82a48ee31ee404981530e020f8c24f8b330e8213143b8820904e247346d18be1198e2a3a3b8c771055a193c0b7807897c347346d192a125863c04962823d007e0e2405080f317c217ea780d2c3258a3bfc050903d17c21c745294be1a07a28a41fc8e4d124a28a452989cd13ce32247fd84e1073e3e042b18f009667054c38083e3093e132c3a5921f00ea1de43278be1053e05dc0ae81c916664b1e5428a67195a2922599c6211666307c9619283207a28a2962ca2b25623222599c3b72526)) (q (ReplayFast.packedGroup 6 0x151483e53458b9246aa9a1c66712bd4a5694a907ca6831f542718716a67f3f0c259533d87460e0299dd0eb26614ce62149330a66f006470253358afe1c5a999cfb1104d390e3388e42a6630fac1f4817326514cbe17d882f05de0be413d532d874613c4276913d1b5e49f2995c5630de94ca61578078a64f010401f871aa64b15142bc50db8802436a63ec66b18f9318e24f8c6302a53a4e16b8e92a64319c4803881aa63b12c43cd86f4a637161c6da5315a35620b2972c323100d49b646784b286770cec403463f93da316450d44d189da01220e3d13d0705057e31f88450dfa057c3d081c70e164c54992920882bf21140af841d21c218fc422815f24da4b920afc63f150e2a343dd8989128a26fc507931b1472482419282750e82292c2db8e3509a20b3463a8ab709ba0bb418c88b1116621b455d83f702be07841ee81c50da54c6e31f8845150e2a343dd81c70efa2d7c0b9890b25ca1d043fd85b714954c5698d931c8c7f1bf4422863f0f421c2c98a9321264b08941178de9158a4c8e2a291cea6431bf4422863f0f421c2c98a931f12de1de42a291cf0ca22b1433b82bf249e07fc48e89fb0b9228ac2ed8beb0d323b6406b898aa63f107498ec233158a3ba298dc2e10f4208ac7d885451bd1266e2e491988c7f266c422863f24db0e8c20e835d0dfe465e1198ac5104d18fe4cd884524da1d049348d911eca10a4346863f0efa2d7c4108823232e14cc98b87610dbe301c5215197a32e193a98bce590ff518fe37e863f104e33dc142870aa4db4c54936499b908a1bf44cd931704624c6c3d583b720b54c6e118870aa62f4c54934931721754c661c5930b1bc94c5e9348aa7143e30dc2e48a16a33b1074413499ba62a266c3a0919c8c7f18fc562499ba4d2266c85d5315908a071c5af841702e61e846c8842907d54c4e338866f17e54c460798c92a61f0434022530d8dfe1e8c82d530b81ca0d92984c6e10e2d499692f83950f0227c285dca3113c628cc85d8a10a37f08c438583b71f4146762e491be84c700cc93282632339325e26f8c971925465e0cd9196a60f3fec5808add8efa2b7296ac9fd0722284a958c9ff07222852932c2070065489e1fc832507b5478e64a91dd8dc63ef28d9c39b073e2712473c24711cd266e55389e1133627e2881cadd0699437e4f18395142141be2e18a528dfb1bf40a94faba1d6450a3b7c64f0ede0fba7d1c38907020eb48ee4dcd9516283486f8a229b2349a44174cbd9492199c51d4b1d8c860fc225bca4909be299a0e3c153038e12dc38585cf163a2b14774841700f215142e89226963b0b8493292d51dd112de58e84b70e82478a25bcb1d038e054c38584b712de4b944248ac505c2324622083e897cb1154229801a963b071c0a9870b163a08bc5f24b1d838e054c3858b1d04522f965628848963b1c2c25b896f24d208d417090a90b9e0244046808f11f320b434c85c9225d192e41891a91c56364225bcd1304662b120e3c4b70c962c740e388ee8c9741f415b864b0a8a15243ba822900f21fc40b991df24c5071e25b8153038e1c2c11585cf0ba2440c91385450c9a1f0c2078cbd07d5071e25b81530e16173c2e892270a9219340e382b724c61dd48ef87f0838f173c2e892270c9a152410588fd011e011447c87f10f861dd4417896f08520a241f581c720dd192e83e82b7041215243ba830d0fe112de25b8a930796192c50781530e1608c44fb8a8d150e1eec36f9211128a26fc5f68d651b9a1d8c7a787190332155464848ef8b9e17444a7464b951a2a1c3dd86df242225144df8bed1aca1f446e687630332155443488af1f562ada25bc4b702a61c2c9348cbd045608c493485cf0ba2440c477894d008a011c36f838918b241ba25bd269197a12dc0a9864b0e16089458ec5d10b9e254a325c4b70c9645fc105822525620fc41f4817b07e6173c47e92291639192e25b81530c7f08bc38544b78d0e054c25b870b12de0f94385896f0d0e2f9411a83f107d218fc32590eb0af2165400d85c91b7512de3438153096e05e4385896f07e11a1e9348cbc896f45fc5f2896f07d20fc40cf8079046a080c4b7874b0d0e12dc00d8479062112de2dc853f096e3e8c7be4be592de49a41708be4a2ff054c38544b7a4d216e429f917f09aa13c48d984b725f14c161dc91109e27006478953038b9e48c2345cf870d154c061ff881a97e301dc5f852ff87d60fbc18382baa5fb1c2c2e7822b12a54bee119870a89a33c4452541ad9072205a0a9c1530ae6170c0d685cf09a1474634c8a4c835b06b42e791d087c727a45308a632176285a0d6c3e302a606b456286431f594bd62db8a3a835b170c0a9857307c61a2c0b981ad07d54bc64f3824914292e0e36b8b82a5ab363c3228faca5470124022860aa51f43ac1f6526f98ae289a406c80d090548e618483050e5d483691c8bed2519054e2e78152a37720e48dd520b8cce28528ddca8b1cea29228cbc3ab24162f5a8c1c395142942fe3bf8e74a0e327fc10c89e6963b3bd44ad43e582f20fc20bbc59f0b461cba0a9c15302ee127c2e185d107ca42fc83884cf17be1d0c8c1907d11fa23d458e9102a3070f944219182a31b3d9c4f05183893e170c1f29071099e46348c485d1217e45ec41c817709a201dc3a1823b23ca2f7c269815307c6460c0bc8d2f07d5) (ReplayFast.packedGroup 6 0x23d24c9d2cf151523f622c8ded011d1dbe1de815b051e0d92179c10f0089057e179815f150e1d1c13a876f26d22a343dd8a7f0efe26244a289bf193a248c8f087fd156e12a4164831903e622c44598ab511363a1c75d821c8edf0bcc0af8a7f150e26244df884526f6283c47e877d155606149b486d70edd253e02a83c30c2a472a491c7c721f60bb43fe48fd8b860bcc9bd8a0f1522211452d88fd13ba03541ce8923109231049174923941e277452d89058ca22faa47ed37b02be0bcc42287450e8e23f41e1805502a6473c4138075264a11ec29290d491fb2a1c33d8ac516760c7c9a588fd120a28e248dc98b0bf1236e3e387f311b62a82482ca0f064a345c53f48fd855e318c559894e90f7033c484476f980221ea2c0c3f505923382179c15f05e629dc3e193451059148646f88b485e70bcc2908a891506266c6b4452185e62a0c29089d926f6282c4228581155619f403386d70ede129243dc6d710f523ee3638bea8edf05cc3b791430d1a28842e48c4514c916061798a830dae4dec50588450b022124252487b95f6242437a458185e62a0c36b937b1416211448284a59c4e28d2179c15f0c5616043be82f312f21294674926915021bd43fd87fd0f06310c4178559170a3a546da88ab058d12969bd82f3140e14844ea815f0e8e21142c088fb0efa21ec8378aab073a24d44bc89af01aa01b49a08a31158605cc3b7868d2286287419190b32082265462d82cf09490bce0af87470e8a140c9bd85210b021df4315891b24d223f42e192690dae09d4491805f0ff60bcc33486c71ad2295247ec6d711f9246e0af87470e8a140c422937b0b021df413a8aab030a246c491c7c30dae2c8c57d8ccf01421ff43fd8b3f264e2e6c5c9821304360bb42d7806510d2121c46788d7114e12cc2728b1104a1246e36b8edf1326245437b87fd1d2e2e4c16487b3257123ee3be862b0ca219dc56282bf0f5233a417991c9140d0bce93488fb05e627344b4899f124a2954091839d14522b2c43d8b2f1e6a2cfc5fe8aba91f749a44c98a0913fe17643c487830ffa2e6c7b28e2b200236d474a88ab052d1606290937b108a057c315815311f633a4934891b124625e449a8a0715021dfc56587fb0dee20b42ac858104261e0c4038db509120ca47074923a4d223f42e1926912461dfc3c187fb0a66169c2bc91ce92472e4c99392691646275c52a839d05e60354036926901423d946c890010d8e1a7c17c82cd094923f6504877f0dee082c2e785d115d62e4c47e829f15c9246e47d815f19d214849bd88450e8e194433b867b158a2c1493482751236248c1798a5523a628a2491c99312b22e6c8478b92923749a4856892302460bce59180a1264e2e6c5c98beb13ae1dfc5658aeb1ad238ac75d87b309520bcc48d492394123274105831f124523ee0a9852126f621140af874511f6281c8e4923b239d4d061ce8325159a3d545fe9001132a316c1678ebca3932754328867717d6294a47dc15302be1d1447d91c9247715149bf9324a393211447d91cea11f423c41648fb8dae14849bd884502be1d1c13a86510cee19ec56282bf0b922c8c9938b3b0f862e4c5cd80a1239223ec416858b211e1a644e78a2b0d3e03541ce8f551d4a3b0247dc2af156623ea854c5910b76165c3b9508f8b1627ec34f8aa7211d23ee18f934b0246318c47d8beb11f934c64fd839d1391318e15790a898930c14103827296232bec48481011db1241691d8ac48a43057c3a38745108a24142908b058b9246a47b2492385ce0a7c575452192f226bc1e181270a06248c292861b0a42185452991a914c217e458280f318922aac0f68ad9018e1774254900123d220b483a81c11621312699291ce92470f0c02a85c9235229844918153155607b462449238bf203cc2fb815909aa077c4914b05926a194433b8ac514a60afc6314905920a1f0c36b815f0e8e1d141e180550b922c8c0508b93173608f4698877f14c61a6476c934109c220cc0798ae126b524160af87470e8a21141e1805526f62c1429285210c2a2e4c11e8d310efa241459d867b264924163e18b93047a24144134d318f8634c457d51c9986a2932482c3c3158a1ea418f934b052624145598c35004a42a45158aa723d2285c214810d070d318e34c8ed90bb61b3c0c7898a960b057c3a288452702057c3a3874500aa2c143be8c62960b47240af87470e8a21141e1805526f619ec56287a9063e2e4c582823d0b2216ec1498597120a1dda9c0cb3b00ce19ec2a281530af24dfe2dc921c98c71f0c3fd85a7160b1b5c3e18c6316094df65558826a6f721140af874726f30edc20e835d0446173c2e882c096231f2c5885377904e47ec0728aaaa6eb10a4842433b867620621b8c3711065453e06580b886e310a411e80f306e200c4511425784ae453a87bc5cf0ba243da847c82f100e0be40fe908ea6e724141494c038722300a9b8c2b704114dbe0d181a506bd4db62828a58a6d714145334c25984a2ad29b4c5c314b54d9e18383eaa6cb007c0775363876e08b41495361875636be6108daf24514d7e515832514014d7634c8a3ca6b710a40188a1e8f3b1e7437b9359859e20629abca371c4e28329aac80726a70cfc2ee483d9f3a20f29a8c407212d4d3e116918ea69b205c7fd92c0a697088415682e6a69323b464488fca68f)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c6648e05241948c62828a41238246ac62b520d8a0a45ee53c8eb1986e297a702ce050a0a46ac6e38a1a9c0b0eec41485d10b9e45ec7028eb104063e0a702c5cf0ba20eec6d18b050a9238148cfcd6114bd38169b591e9186a10a43dc91051f2d365e1018046960b44f493e4953a4f628a227fd1b714fd05861c68a0a824304840b08d97206d05be11782e682c3057c41f81610dfa04840af8a8f0b9e170c2e485d114ae254c0b7874b09fe1f843f18f131c0a199c930827125fa08ac3b6820889ff04842e18a57151e058437e815f107611ac582930d082b199c930416f8242173c2e88953151e058437e815f044a1c2c20a87e10fc605bc789441582c21bf42e7874102be105427f50bb8dc2213a81bca8f0b86295c3338a8f17da2a22320cac50c821ea4675487b81ae21ea0b0c15f107e05827dec7ad04521c2a7d1cac510424bea78bc23120c5378e3dd8a609bbb117441d41218242365e41f815e98c728544fc8beb138d2c462af932a879b281436b8a06851308b496841e9812a024c3f6413d8fc2365a090c121079a058437e81e9027a2e243f6830d0b8617241448a85146e2a2c8e186df1c4e4cf450642898126173c2e891f30512327c922413d83d21d2c09083cd0f72058437e85970b4217242e1813d162225044dd8a85146e27d45458a67238631d45b186df22e238dc11e88071c4e0ccc5068907074e1a6c623838496231ee437e91f905124b0492889931aca1b7c58687811bc50a2640b877d0e1608ac90941e982c21d0409086fd0b92170c8d29345268104f63128ddc82430f343dc8121150a0584144874113ea170c71b815f0fc21f8c5c381b1146e26ec4a086fd0b92299c7028a2306560e541248acf06ee1c7421592868243170c0b082890e820f340af87e30fc21ee437e85c918c638140b7870b01da448455987790a8a1744320864d011a08a411580791bf62c4440d845103d20fcc0ee8483035e04f40904e0588be173c2e88da30a02023431280570a5216442dd87a30ade1c2c1018fa298c737540548bc7003a006c897801924ce23149a18e0511c200e47268b9d102e3d3c71b90330f2e0cac1ca8c591f7a219238dd2c514010a260af81610e96170c13a83cd0fc61f842e48c6314ce1c6c5428b871492288c649845f01e60a22631c6fd02be1f843f1874b0b86173c631816f0e160894918416f8efa3efc3b5881702de19443274c63803600649339343046240da561c22f1d350f361e6815f245e288c56189f5072a2a141248a37065626ec4c289410b922b3c533842d08560ddc08088070dc21b8c39689071e2e17da561c3cd02be48bc511816104ea1d042e485c30e3729245428a6709be16dc4dd8985128229642fd810301fa0404963850d233e12840278697154a216c38d86e315690f360af922f02c2170c9928741247e42ec2e492451ae63934906881718c60fec017856124ca497c1e68bed150226cc4be89f114c62b0c8ee8864a48b49444c986672489318e85d881724ca497c1958c6326932fb454050bba17628c43dd8a32a47f057c0b0922f0b864d2437e883b08a2113c582801d003600643be923ea69315243bd8773053e1df49a4842910754d2640b86512582482c327832b02ba0f82992d3250b861d2c0b085c9268a1bf49a05345997a48949288bb913254d0640b877d0e1608c4909532582c21bf40af84150b9e13fc3a55267803600649a1934889ff20ec228844f08da11ac58280890036006437f9266882b025c2a4926b0ef61dcc15c87a3004616fc20a85c909fd372e36f8dcaa4d7152416d522f889a20ea847cdd50152007400d8019206623d4820c32b1a2d2c8e2a48af88a43138457041cd839a075c0ac41618b861d1c13a862b02c233a441c8b23150a29f451b8a8b14b21eec49191890f121d843b187fb0ffa15f46da82a10a420c62591c16119d2170c8208747211e2e243f691f50126173c2e485d1193e47cc9598ac30446307c58641618b8641043a3815f245e1ee43f18837164625044c289bb150a29f451b8a59170e1b5c87d8e9703621c5c11e8bd714460cac6ad824f0b92299c27184e115422b840b087950dee0b243fe4b278dae41ba591c7452082170c0af922f0fc61ee43a391f50b9e49ac0d89325164e470470086d716461e44993881912461fec0cc886a964f140c593881aa64b4b0494c526b8032006c91d923fa686205a593c3fd07f6205c5938791135649ac3cb8865119612d424584870e2d48ee00c801b0f2223d2917d04102be48bc8e4883aa46f0edc91f522fa082423a8faca7724a232128efc3b706bd423e3a3815f211e20ea8e4c44f08a22e1a86ac31f0905423e227845108da11ac00e80190152021c00d88f500861b5c8fa916ea083170c820883919d21d1c0af9237005e423c86a8ac320de205c40c92c12382482c928855f07f606641fc8c9d156e199c651899f113943561d58c2123f1423e6748839089a11ac561906f102e206496091c107f2199c87c89fea0df28dc42a8a22a08302540af87e10a92410457c817d80ea15dc0be50418a92057c3f087729c9729645f58a0c98c72c346314e0f94524bc46fa8a1498c72b0c4f88a1f100a2b3a620ce4b13d20e5450b4b859e5a0fe46ea4b11a5824c1c33389fe960b477c572c77501da1c2a561ca3310aa287a4d7c01b003a) (ReplayFast.packedGroup 6 0xeec39e937f254e2a3476882df0b06361c362910d03b6073c2415111a1ee1a34632920c9c0b280442093ba84c743dc3468e0514c2281c4218841150e4a948fa911104c63d92702d3b71082381485cd3ef14553816421884121ee1a3493b936d1a8f43dc34693f110860eec87b868d1a8e381482290b9222341141dd9111273d41169ce939e9c0b4e6c8224d47908643dc346920d24624fcc6a38e051ec94fce1dd8cf2a4ef210487b868d24ee29a49efcdc7142d49de4209276a7bb4a9c8225277a54e49da9dbd0f70d1a21046328a0ea5fb3c7468650b984c64bf48d2463d9e0647ca252c231217110569db8a351506295c9ee84a50dae1b7c53d8a89082a36ec9ef87a12076487431e9322882b0cd441f8415151d12969db84a4a7db29fc3d08a8ca76f4f7442193ed14624edc54253ed8d1a210442193ed18ca28e29f6c84127da1a34772936da6da2a4a9f8cc6514d14fbe6b08a38a7db1a346328a5aa7d72fac4ee53e9803200749f44d478c3e01543a18def0d8a07640e78d469203006400e801b12014fa600d895ea7cf15c42dd53e58ca2206a9f1c31f045e26d29f0c4c500f14f7687b8a57146a2a0c090833527ba1b5c36f8a7b15124f7c409883f0f424f4494e81ff0e0613141178ac5239d4f5655a8891118e4f542ac85b709694f7e7728a8ea7bb43dc25253db9c264f6455d8e871ddd4f663ca821b15f54a7654793a314f541ce7009072a297015494e5077803e41da7c9cbc71f2533ce2e48cf28c131174304508d83b6452a739c41b1ce51046208908ca2fb0dd4081810122f93cbe7188f2ea0a738c48294ea781423a9a7bcc02f1ef14a7630d929c9c4301047104d11a03e34429e1c3a3278541de83b81809f27021c7c94b0587462c12304c7e70c11452e049914aa2eb3d6c8ba49ad8d7226b24cbc335132d4f3e37193cea477007491d536388962f5a98cd3191bf5357603b8d5ca2cf008c8b351718dbe45c2884c325221123f63f188fca6830c7c9b1531b8e1e4d02941c325250541b62f981829dab15dc76a4b7987362de2835c553263536de1d18bbc99df025c6774db58aa636d2302c1c920d512563028db688cf125423342e585ca41b29ebcabb17e62a849e78ab4936b0f0c4da53d597d61b3436a869b03cd49e65f98ebd156a1a6c93c53d3967e12d29e8c7a10e094f3e3e3824b0e311f3e3e7824f16c54f360588b32a1ef210c87b53a38f421c0c9d18704a79733a440353c98b9e2bc2699c4d51a653c067808a1ca78f08cc382538f94b629fc5348a87271e292a9e2c77f180d2b5e56b8a4ca1ef172487b53c384624b4423c829ca77b4dfc11893b3853a0a6418e8272a62b15ac38151199eb6276a87bc121262a43dc1dd937f223217442e78024a233048498a90f707764ecc9de939f00d2444661a87b924d2361c2e79111099644629e0cc8727294ef695393b382424c5487b83bb10824dfc47753af84624b429bfc22b1ffd43de42090f7242f491454250f78e3621049dd9315275e210487b8069242e4ecc9de937ea77f315c52153bd8242174464485cf15e208949a153b3a76628e269ecd3d14a543de42090f72777283c76f8c34a1ef43dc51492c127732fac4e450f7a75e21041d790f703fd4ede9288c88a75f4ebc51b8a67144621049dacbc115254ebe42093af14564a9c51c53afa75e21049d992a78d324a9c61a53b394b63b9450753b1a42230aa9d7d225275b322450053ab877e3b429d4c0df06bd4e9e36a87c710f14e961158af0a747487c9d0d2ad01da1de29cfc3a919e54e761e08f5aa7373d6c679539987923d6a9cbc4d50b4e149a00bc399002d4c5642091f50b924c54922536da70e20b298ad20d0a0a4e1498a4f83a6da2942170c2e100f133ce2e885cf1f06365c67940ef817a0674077539595be0d7a9c9c1ab0b9a03ba9c8cb3d02a14e3e26f8bdca70328143bf8a08a64b07fc5184cbd9db2298a090c1211086170c9928cbd2702281c65e8a87146204849c78a770e7e01729c7ccbd150a4a5c5185381997a4e045408a850f0230ac529538d844633ca9c0ccbd14622a1c9c08a1d085e17248f45381997a048413191f5a3ea2a12976c38d0732271a65ec121108232f2664c38302224bb265ec5c90b8633240908cbd0e7a1cfc90bd20903fe485c9bfd2c10d3249ba65ec5c3264a32f29a2c01911e932f665e9344998b4e3491191bb0a0a470265ec1210e8617249bf9381197a48c48e08cc514b54e3641c92232717205c8dd5389861609ca9c3c7c315254e163e18a7ea537025494d4e4b9c96276a9c1c5770f6d4dfe9bf938194fa499452c537fa4624dee52d935b94fe2b445255345a3b233262e18cc89d4708cc751870aa5534aa453f5341a4d21eec546532b84da3e5a962ca55258a28ea664ccc9264b210409052c597722932664c5c9258a0484664873d234a4b140908cc90e7a4bf691192c725f74d145f652c79ac2298a962ccc902421bf493d83bb261949ee3858233045637a42a491f30fe22b92131c73f0dfa0ea498685d10b9e1c2c131822b008a2c0a664c5c91991499e9038982a4c312bc5254cc9824233249305265949212bc96352619082491654991ad18c926be00c89aea41b483453f523f908228e2664ccc9024248fc4208a7ea47f04846648841241b40bc52d4c0f8416303a664c1212462)) (q (ReplayFast.packedGroup 6 0x193c0b992b30e6e13cc053940f0a7e2ba43dc8d971a8a127c63c83f323364be494a940d94fa27d47b38a0ca567210c3d78cc3099e21cc6a283e9055601e42bc85970b261cba439d1bb07e64a52391cc3714a918a651e8c37148914fea078d4521d615e42cb85930e49145604b859d282614fc2cc8c3f0e7243ac439872e85c3173c2e880690e62503c6cb8d4528221c2426290ea8477210c2e880690b9e507c28986290f5e0b8439b940507ca1c8c3f7830325660c24a0483e90c9a101c87584090a2a08ec919c3c505350b86421941f0c521ebc2e785d10b7a13f4170462980d2173c2e8941f0a26210c398940d262a0f949f7862902e61fbc959830904520fa403c83f3098a1c0c3be92331aca5082631d20b18c550868d69192a46748cc52a541f9086174403490f728423d5e2e7806923e601245bb8f57229148ce6158a8a9eaf48cc398941e8637350418d8f56a84f28141918a1aa84b17443ee85cf1bda0242a11c01d003601248a454058e561c9418687ee85c301a428984cf28361fbca049405256605cc32683e90af20b82a10cded0fbe006a8a4d1492521507e27e92910fbe4fa44808b871fae26baa0ec7bd14a90f963938265040e0f947d946298e6e403c1338628a8371cbc948820707c918a668583810fde0ed4314431b8cf642b4562867d15560abc18d54199022147414d541794be29fc8d585f6a82b1cac4d88724a81b13f4a068af0a82716742cc8724a82317442e78d972791503e39385a10e5550366cb872aa62b193c2a7856726294ffe9ff89daa8171b7c3b15409a80a0fc2a03c0231cc950162e882b12807173c0475401855e3efc3bc4c2998522982883c323220d4ffe4ea850513a5331e2e791f9008a331a9fec70905c61c0a54fca25153e287273dce7b07e14fee3c88a7ea7f3281c5078a0d0a0a28129fbc07500e61eda9f8c93912fa26cc55e53b1926225d44d58abca73f15dc3da538f96e629fa9b3c38f18b54d1e2e7808ca68b097414d5339950a29f436b8afca6634d9c1f7401794b2276c5068a7d13ea005c52452c582362f1a94ac81b1032264c3c391c0a4a3019446784b4a45314bc296856d0b7534f61e08b9e998b0f245cf4bad88a62eb261ccc5714252c2e08a8b0a80d31724034431ba68a363a034c84100d20c6c52f8a6914c2210c9b5431b80d2210c9128809039e210c533831b18672fb4531431b94d24d1c9f9933a80d3210418d83bb1012073c203835f018e01a44218c79234e30cc2208d3d273e0fa46628c391d25469e13192510bb530ce034831b1086098c1dd8809039e101c1af80c718660c6c421806904c60eec40481cf080e31e453e8a93235a288c9c3926507ce30e474983e91ac710a44194d3d8776101c1af844116c2173c6aa920686372104034884304c6485c3338809039e0c6c69e8a0f234e4e3c1e28c3927d534f63338d61140e29dc50e83231fe130e63a18d628637199c1d78b910b9e03cc76c8a0f150e29fc3c8831b18da27da18dcb9108823084914810d27d501a6420831b077620240e7840706be31e4119822b165a30e497f80ef1a7a294c52a92c514b601a49788c049a7b210c40481cf063631e411583bb080e0d7c61c8d3d1ad3031c6194d3d950a2a4c8d68d69151530e62039347266210a4222844323f22dc489f431b908234f440481cf252a0c6c0918a5514b6301411e92f1088230e294aca87186e2a0218dc8431a7a0c6c9d88a929a7b210469e8809039e4d1c8759295150e4ce48f452959012073c9a390eb26624fc440481cf252a10a49f98a0f144a27dc9fac323071a2b3a9f9c42923d14d1e9a393f4a7e34fcc9f853f58f4615148fc921ca7e71cfc6de53478f464d1a9f8c84324894fbe1e38f5aa52b11041d785cf0ba22e441c080451a8a4a54981c40b1f7d47ae8f59303225d4f7622b8c20a3d723f400d91eb21ed098e1318a52a77701d403987b4a58b4b1452953b784564dc29cec3c126914e6e39f93aaa693103c81a835f0466039403c41538e16054c38253458c8a0fb2953c8fd204a43dc05452899f86139a66dc087178e336c8194fad9f5a0aea918cbeb17f603dc918528789c24c2293dc85b17e6014410a8280a4ef0c8c51252318cca38b2906c66922230794367504f890e1be2822d04521ee26bc47ec8fd02f6413a87bc179212b498c981504588b247ac22d801d268940ee30f8743212923f63f182b511fa152c3bd4f838a921f8457691f89eaf2fc49c14c9f906220b421487b91bd930a69b58a5e953f4a2451149b782064a1a131cf8314b5073e0e78263152246646328a82882b30a42ed4263839e10545058a8314ca2a7c36f8a8904c6288422683a30ba240942e78c9f1b4633ca131ca3504c620fc5418a9f151e295c4db868d1c0b04846dec667213d36ee1db8ed0936f26044db893d0dc61b842fc8d4782022ad473c4ae58e823b4254fca57107e2a3c3338a9f14420e8c9e04a9f90aa28d2131c83f14f6295c8178a8e839f10541318805108638140e78a530ee22a144208ff1207a30ac53b849f0efa49ec9a441cf908643dc346884126da10541318e0510821b5c42190f70d1a073c6a392c1145e411493741cf908243dc6de88431b761b7c88881cf244a298c40b877d207648745728a9f0eea15140768f5685bf08cc98241cfa1ee1a349ee8dbd1b76) (ReplayFast.packedGroup 6 0x176436382cd1d0d1ac62c8915a8c7b1adc35a863d00364abc00c86b1225e170c9f4868d238e20fc5c3934323e640cc66d8dd5160a3b9479651f38152170c9f4801b0032238446280390423315c2ec8fc3287a176c2fc85f7188a3c2c367810309c6063c43c8211279e38b2108c10109c613840818aa50dae384c10887c721f5471e31e85c30d6a1adc00d92af00320124043828d107e2e1c9a191b58032006c9384dd9807a3392323c739244118f632388fd0d62170c227883f25f63764533871b074618f26ecd1f305d21a3493a868d0c8e170c358883f1bb223f40e791f325f60ba44dd8a851282261451b91b50a0617e407992bf173a08fc8e38a0d13ea0c9474288071dce17dc27084e30bf21b5c371923124f219944c552fb8c8e23f435885c3107e1f8c174868d25f628ac9128a67142e0cac4b689291996205c70086cd0d9e1df44358775085a06cc14f83e0a5f747cc32388fd1bb220fc346928585d226dc93ac6671996176c2fb85f91dfe1b34367857f289926de4dd8a85128228dc511832b100e1b8c2fb89b70bf147ce32388fd0d62170c6ec883f05d21a343158925133e25a45268a5314b228a476b8a15199639e444485f709c621b42fc80f31e3a07045ce86af13fd3b5e6658e011cf23b5c271903110d937662e18647107e1ac43f1868d1bb248945338c57147a3214a088a5e9daf17f46818103131621ac76b51c7815a500a8bfc7a122fe4f428afc62500ae2bda6ecc6470fc61a342fb84d51bb247ca323c5c30d62191c531883f2895191e32385c3089e0ba434691c7107e38c44be8a811326176c2fc85f70d9e04a427181b522bd38c62fc85f71c6214860798b5116f62a1436f8ab720562a142908a22a38f170c3158925133e29548e38a530f7617dc27184e1107e29643c08ccb17da35943b092eb0cd60b2c43051a5a5f64692323c5c30d6220fc3238649a896298a323d33f0c924a143f386b70d6a1a342e185f91dfe17dc71880f309aa5024a0a883f089e1ccc41c864723e2205c8038993258249d48e04647a876191c5a2906ea50b4cfc41f85c30d1a4a1299fc83f0c92170c22782e90d1a29545148a59289e140c2e1899f124a1f9c3468ccb1c022fb433588652822232c528933f1595513e3c08969133e249451d92f51c0235947fd8c2d0ff61b4c1f989ff06261efc0ef84831c660ee44e64649889e1922942d2851326506a942c7e716f617dc26a8eff0bf20ba45248e5d0b6e136c36981b513524a1443c544d836a04a443c47718ee250baa25d22517da299a290cb170a422ada108c4e1020604049eb89070f2a084437b50698e6a41a293ac6d9193a2b2c3c4880709520ccc195890324ea2782a08ccb704ca47caa04c73b282119263249408a893015449f544785763e9295fc45d257d2e6653e8b9915095116227883aa1e31d04878544393b63fec4e452ab950a281c7fd8a30996b4aac65a89c4a8831ccc9fe4d9d87863672a14d429146150fe0f1886a840308045798db4a87b157c2ac86cca8772a2c36c8a7c99471eec55b87fd0592328aa1cca27145e2e0c5154e9b84663a6aa1bc5b7059a3c4436b90fb1d2e1c5c1768bf309ba21b2a1ac69b10d950ce4368e78a5930a7c9645431874e0e0a6c4c31f1b1150be5408cd514ed50b60748364a8570ef47685429940e0fe4542542588a2026aa10c44f198141a63f39068a83f1dfc3fd4cbf83d632faa0dcc571489504612f8728a7171264392527588ba49d2959c0a507114abe35a86b700392dfe30c8b7ea4431f7c834514195e2399411a80770995449e13083b32281425689389829fa31df438188389eaf1f7c3bd4eab88b60f926dcc841047525ee1e0897a8d17116466045138fca13dc39243e581263eb211dc23b0a2605e40ed90950476144c0ed81790d66024c0348fad012602543f780231d563f441f24513847601a428985cf0ba217246dc8f570d89144e421823b00d2488439887370b9e17442e486490a264e2c0bb82070d160fba910c23b00d24f24910853f25664aba9f5c5f7142d4f262cf85a30e494e2e00d82b107e214fc187873709fa37627d6cfad07e14ace18283090e4d26365348a0f144a26344ee5295a7d6296a8cdcf5723f13aae011801f012611143f7941a96ef1ef452245159d5629fa11dc515047610a40348b7710863d5c8cd87310e6e4a528cdc0691eae025c04a940f04b6080c959929509e6029c3dc85971c46127c8cd529599864a548268992a56701a49e487092186127c3dc919b905e466a7abc5491ead4a5641c938b19853d5e3ee8aec9c1316742cc8c3e984f0aac1f74b77a3f2145611d8515088a382228ac0690a2a210c2e785d10b9202347ab4b1d8b9e1744170453fa82a0224573872686370c3c3f742e1808e0124395423b8b9201a442185d104760b8429f831b23f22c74a0787370d16190c1f54b1d80462bd44218d4504b643ac2b7868b10e713cc711468b90e6330a29fc09717e21cc4a07853f273e1c1438182030ae60aec345453f8fba37b472884f716ed0b8611d806910862fc42e8941f273e0b8429f8023163a1cdc66184fd10e6506c1f483090fdd2c7603483e50fde0c2458e453fa83e01a428ac5d10b9e144a170c7310e0a1c0ca0284930ae601248758c26847701a42e888430476025404b94250b9e144c17087af0a2a))) (q (q (ReplayFast.packedGroup 6 0x4aec8fc92db1a891bf66748719238d09e62268d1f1e1102862e1883f0c92033431e80a1024220fc2e1862b04f11ba64da820304e509e66ea82791b7a1ba213cc8fd1509028641f85c30c92170c41f80cd0c5609e405084470ba2087437486fd080e2aa41f48173236208ac11982ba8dfb199c5ae85db16f6471c92d90db0fa2205c8378f3d019e287c1918797100e419443246e98cce20e48c385db16f650bc40f84e3143e29e40ca8b0512462dcc25882cf27e102864c28a8b01422a1213ccdd51499033610e82790c7a48bc3f286e9019a38a43338e310dfa11342e190148dd30d9c3b28cda84f338a406686671866170c71480cd04f21bf45f886e91e362dec50f4f1b872a0e5c5bd89f113ae39f639a942a8dd3199c642870f0bb600ac6de903d16f6205c6b987350e6641bc79e8a1f14661e5c3cc83fd13e2506c522832b1576019434b84a1100e1ba48b98fee97e3199c46acc8517da29e237ec6672425153e50b8391140109e60668e290c7a20fc46a87e50c7a111c2e8821d0b8609e43338e3102f2153c5f8939f268e1bf481e4e31803a46d213cc83918550336714863d0b8620fc10e862b14ce0334226922f0f721f945c381b10eca28dc13c9015141909e65458985128226ec19293150dd609e41ce839b13b645344fa4279864a201c37286e71cf63b9c33292fb019e17741a5834d07ea019443488cf113e12d410f85b710020c5413c8f1b1d791d962268179255e3eb41338cf6819b38a441f8a670c7a2a2c10e8a231c6239f451b832b262a033432886650cd2458c3dc87e5170e500c0d8832b130a25044dd85c3100e1b94373935705421e143b285330c9e173c2e8815d12ae0f7c11583f306ba0d8c1dc80eea2c7170c41f863d1c52299c7188e7d144628dc1959315043a20ec214845108d611bc86185cf0c424cfc1ca916313e94cfe511832b14ce37d4569823d13b638fc02d90a0819b170c41f863d1c52299c7188e7d144628dc19593151516087499f87b90fca2e1c0d880cd28070e2c1ca89f527ab1cd476840cd865626144a089bb100e176c37286e70bb2127c65089f524ea2cfc9ab9007031203340c783dd0e5a33ec8b9535790ca2fcc427923102023e1299fca2314ce20ec214845108d611bc86186210bb2127c65089f500b60e548508ad313b54c56a1d88069cfb18f410e88d5080e1f949578b869c63288c5458985128226ec3158a0d07220c8c7738b051c6228dc9ab86d90dca1b9c73d866525f6040406780b91cfa300a97dcab5109e2fcc44682a107ea41660b583de9ebb0d2c1a683f520b139ee7738ebb27aa1762718ca230b8628345828ee70c7a087422388d50ba21ee43f28b8702f238c42a7865117e24e7c2ec93470dfb127c73d454fa62a193c2a786fd0ad639ec7d64e31941a288c5458985128226ec53e9189232224247188101180538a631e85c3107e08745268a5914aa38a4226922f0fca4fa47ae927993fe40561d1927919e53d762e1878125f538a62e18a5914aa18f43c08969133e249410e8a15267e500c514832b1c5202542bd87e5107610a45578a5117da430c335866d25ea380473c87fb10061f0455c886d072a3d72714c5c314b2295431e8781043a4fa4228883b0f7238a45288bed0ca2504498a8b1d26fe08ac1dc80ef2029504639992f50ff538a62e18e29100d500e31e821d0b86235420387e5255e4fa299fc78113fe4bee7fd8a2912d2267c4928447024620ec4f387b90fca1e049f481b122ad4abe0bc845b07d502865bd80a1144547ce16b82ba994708c41de835c89c7138c8f940a18f76028436f8b17250e2adc5dc8b51160a093c5708aa10bf2226c35a877f193a4f6c651528d849e43ea723c7c11c8d453654b8261250a4534577528584c238fa93cc111286149d63c29271862e1ff2918c86d156a040448b51f38d2e17da8adc32b155d41be020803d1daf17ec4b64e318efe507c3f587fd05de21aa5c4c25b281d2c9e2558abc8a43291c2578a7a843b18f429085c3043a20fc2e486488ee327f45ee8a048d6f28a45178bdd144d087631e8521043911661ca8391072e27d4506942b13b508762e1863d107e1adc22c8121043a18ac3b888610dd60ba404b94450f722e244d58b7b251a28cc7269275167e38048f949ab951626ec4a08985177238c434b92870d6923f654586df20dd21866de8a848ee329645148a5312d2267c49282e910c21f8c6ee8a151cf23b5c34b9434843b1dc435b863d08b2170c41f82e916a23bfc10e87e31bba0f4c333902f145e26ac50d9073250a2c1434b886c87a747d45938a7c843b47d46748839100e08748f8881713264b048e087bb07a62baa10ec2e9043a2a2a3b8c5c30d6e20fc52c863d0c562184290c7e3288911662e1883f0d6e23f422c915b0ee21bac174852113262a2c40b881b24ea1e5c3cc900723e71a6c34b93f08a43471c36f8b170f762ee463a92871dfe2d4405086b50a4217e28e3ca8516f62a023b8c2e90ee20874545902f14f108765a887bb156e2dec10e8a7c8ee31dc4542515b907e23f435b85c30c5637564308a58960b1a6c818486194aa294c4cf89250f021eec5f68d731b961ff43fd92870cd619b4165857d10c11ade31e9420843b028464e877f0f1207cc3fe827705920c6455c88b31dce226c10e46b58d36216455088cf27a6) (ReplayFast.packedGroup 6 0x3c6c1e180550e76412484f8bc709e6383c29780df0b2e2e3c5c58124a13f1cec1e1805522da3c6c08581d703d602346c584ef01ca14bc296856d213b443486a80789e370f0c78d813f0c3e423e5de8844a093097c18e829aa08b0a0c3954fc189e63e0e2dc852a9e373c6c39d813f07863f047c183649f833c6c39d83c300aa45b430d820b046241141f9841d20920c741418fc0a093026c39d829b04be412422881d91a5240548c8507394d60ce452f5049a23a029a822c13f23f53f067e08bc7021641240464f1b878604fc78d835ea06f1a3c108502594b2299c5398ab18ca61a3c5584f1b9e36026c30a861b01e60fcc20e901da02a299c19c8a72a02b352440d4fefa3ea206487d8a7c9f0711e44da4f1b80aa0f0c09f8f170c2a186c0798f1b06ca0fcc20e8f829e2f3c5c3a093bc9f07098c830806a9e370f0c079813f0c2a082c1188bbd1e353d761e18bbc9e3737740358ed9271e2a1a061c0c3008939ee6a4865314e50dfe714829b09060dfc1394e29812e024c18e829b0112120a707c3c300aa362c297852d03da15b4702d10d22c201e26b9c273012e024c6b94ddd985229a26eac045024a088c12c82989ae7140401081249a8f042c699c1eb15b1347e6878261137933e61ce8c6386524272619c7330e052ac62ec89270d9a127c69940b3816606545584bd78776379a5e4cdf718ad2e663a193aa906f20d441b81dc964719dc3498a2c957b2c3454349b7960a29a24d5c0d703220d2a4a6d30513b923f60db81b506e921869748a8c8ecb296c9308a7e8e37148452b47078fc6377237ec7351f511ad645782a28c93272488389fa8c7b007400c801b129911669bf8b1c87bf0c54436437ba18233e43fd42958f2e4072125c22b02a508761c88ff31dce384c2718b051579026e42085c9013505f652c814f990a294209ec49f0bc103361b39130814328bc51b92c11909026e2e180a1019a026c52b81cf027a35043be883f18562a3a09ec0a1019a18f42e1809b039e08740a7409b8142026c812844d0c7a0284066883f01361f8410e902508da11ac0be8121085215242e1824b06f649ac09e877b0efa03b40828d67052a4dfc6fd92ab0e12127c81e8e0e86f7170c05080cd107e026c0be87e1204a11ac236824b0a9247d41bd86671382205a1bdc5c31452192450a424b8c7a048410e87e1204a10a42a48a85146e288c1958d1d13ea49ac3bd80ed020a0a520bec63d0142033441f809b0a921f8404a85c3043a34a46a0842924d61dec3be817d08d611a423780ed020a359c59180790e4e1cbc65b8e3f003e4c6426a862100b604949868159183e4514631871b15a6510c4e2409b8b8620fc06680a1043a18f4125837b0136113441d87b907be299c89790150e350f7e1ef812110c236f451b8b870d6a405422c46b58dc638dc38c89f5047a4d8a22cca0d1dce0c940d88985128226ec37584590cca368c4ed92a1073a03544ca8c5b093e3d741fa820b0e0e3a9a22cca0d250e26144a086eb0bb23aec59f8e2d0b6e137c5e443df924a267c5268a5914524fa45298e4d1cf24a1c93c8889036225a4492862b064a0fe46d189cd073a3e045808ab502d607d41ef437b8142092c2e1883f019a087431e814f024209e41bd9225213e299a1bdc5c30142033441f824b06f618f410e814f04f2053c70243d39c024c4c839437b8c7a08740a785c304f2472431e812110c2138c51b8a23065625044dd86eb10761ee4943837b08b245f21bdd28709c6288c51b8985128226ec2158c970d6a26da13cc925133e25a45268a59145228549f48a53036239e413c87c5258509e61958d5b250e48c455a824f085604041bd424b907e033405085c3043a18f413c809b089a20ec3dc83d323ea1bf48378121250e2d443b284e311fa199c81e8e4d1e7a322440d881707f648ec2b08abb00ca2fcc0d88aa1119e092c50284b526222d12125c6d721f6092c61248fd970e29f45cc926521f6135411e85cf26c6368c8af46fd924a267c4b48a5914524fa45288e4d036243ec74b8e010f222dcc3d98ffb1d4e4ae213cc5c3107e09e41e9d22514ce321452f427984f2170c41f821d019a47d437e906f16a2138c3b283d3211e199c81e881b1c9a06c479e881707f6158455d8aa1190a286c46d93cf065645cc12792871a8e0dea1e9c5c3019a20fc1e947ed8f8e4a323b2ca37205e28ba37ec5c3145228545298649a082294213cc0a1043a18f40a7cd290fb650920a0c20704d5026e69487db08be026a066c0a1043a05040668f8323d505061b38457204a43dc66d40cd888e20fc31e85d1014243dc2e1821d019a4a9c812883b27d22e1c819801d00361ee446280392686176424f85db167e4a1c6ad80c702821bac73d8f2d2676101c1af87a30772434c7ec8503019638b20a0c5c327d22e1c8179044819b34a43ed845b2336026a050c83f206e170c41f821d0c7a18ac06680a1089a20ec3dc87ed03d216842cb86491baa09e40908141029e170c3158dd50dfa2dec4c98d732426176c1f983a3189d1bf6375862b0b8618f46ea844d10761ee454592bb135608f48b88bd713e9053e37e823d07020e241d685d1023d050654092ef093e4694293852b0c4a053c0a0838284f30284066863d089a20ec0f4883f0ba209e42e1862b1baa471c31e821d10761fb411e87b90b86)) (q (ReplayFast.packedGroup 6 0x3c2023c3c301ba351a012c10b0786009406f8ad908f60f0c9d48025845a12640a68079021e0f0c02a873b22da41240238615047e32847e0814709de009211fc73b098a12e40488024828f08b424c814d00f2043c1e180550e7645b482480470c2a042c6508fc1004a13440a38d32804b023401284d31f66026c3dc8c35227d051e02381470932053403c8055021e1cec29585710b4e186c65086b1045a0f0c824861f09a21c9439587b9047e0d64141848304af1144422423f845a053408783c300aa1cec8b689b510ee0c4c6f488390ffd08b624c814d00f2043c1e180550e7645b41b88f5d01be0b0427784b90a550536087873b0ac9043e24c80470c2a186c30f810b07860154087841d04ae1d040a68e0500f2037c0a3822d26822d5c84e92d1271105361e18bbd024210741e18147029a0c7411f848306160c3c1838443089e0a4c6fb820b1c2e11820a6c0df16ae0b040a38121083a0f0c2758273029a20fc35e85f510ee0a4c0c0846d03b917d6090883f1bee02543f8820b0516120c22284611556135e2a1877288c3218464e8a77270a4aa20a6c0df16ae051c03b841d078605fc0a6828b0906031c20e883f08c2048c97f84d726ed13ae92c82851671095e0878499008e186c02a8257063e01e47ae80df16ae0b041b884b9093614aa12bc10f07862ef424c89b5045a01e411183c300aa0a6c087841d008e037c0a38d971c52095c2684371883a15bc2b88826821f0f0c08780c706e20d7a269c95711ea36a464244d1897200742758f8286e3043c063810b078611ec56c410f87862b9408780470c3618542688263234e176c33386c914fa2a4c9c3806b06e22e4a268c0470c36026c0a7c14f16ea29620a7cd4916ea053a087c0470c2a186c30f810f0136211212bc28304ae09ca24cc10b078603940f68ad884af112c65f415f87860154374829a821f13445ba8e0a808f042c1e1805502ae367406380e901be077c0f5810f008e057c12b84990bea1afc2698069024248a235fc5f502be042c6ce81eb00aa0f0c0ab80e90e7639f4824801d15ed134e26992288beb042c02a83c302ae037c6ce81eb02be095c24d80488933182c27692a282bf011c0858bcd0bea043c02a83c30216055c07480c70932057c04d806902421afc18f80790b7214c424f84c5182d1afe2fa810b00aa0f0c0ab80e900d2048414d89b5040647e22fac49900aa1cec279852f0b7201e42b2c22d063e26d20afc10f021636740ef80550786055c07480c709a650ac0af44d38e82057e0af84d116ea293452785f5124d011e087810b1b3a077c02a83c302ae03a4063868d008e37bc39d8743024213465ba86cf1a922962023c10b1b3a07ac02a83c302ae037c15e825709a201541e1810b1b3a07ac12b82bd09a6011a12bc22304ae006a023c10f00aa0f0c085815701be03a44af804712ae2c545ea86670aca1d049204565a77a2bda269c5cb057b1afc04d86c4821f043c08580550786055c06f80e909322d5c24d82c0821f01541e1810b02ae037c074849916ae0b0420e810f269e01e2087c4b90a5216e49f3856f104d042e78d810b0b82043c24c82bd16ae172c02242bd857a042c08783c309a514060898115021e0f0c2e580450446095c7c7846089a7172c23490b1008912661e180e506ff07b46c542bd8216044c0878f1b0786015415e85cb008a088c12b8bc709e214a42dc91b8857b042c0898115021e427c1e18055057a04e40f6837f178e381425c80450446095a1bfc0971f12008c25c8273268201e215ec10b0b820dfc3a08bdf23ca134c3a1909f02263c6c1e180551b16039484e80770972481c1118257178e21142e086b9225616947c7835d10720af43dc83f3041208f47f7410b86fe3c6c1e180550216043424c850101ca04e457a8564982f17741314af5883a2d5c92c9207045a0a2c03c8483097244f42758d9a8acb14040638499213e0dfc3a1812101e63752280c10b0932427c1bf874302421d0478d80f3078601546c58db703be057a24cc3c30931042e1e1810b093303a47c5410ba13e0dfc3a181210e823c6c07983c300aa042c85081df02722ef40afcd7320e6057c53382798f2226920afc5fb067213545398d49207a34d436a41218136057a085c37f213e3c6c07983c300aa025408581eb03b2362c06380e50aca140424c827909ae29340918121182d09e60eb8093012a45dc96e8af515522dd413c4af5883a120c145918e8acb075c84e80c701e62bd490384b90a5215bc2b8856525ba46746ea4af583ae42743a080f316ae2bd429485910ade4b746eacb751ae7293460bc339149d2dd673d85da95eb2d5c01180f317be2bd496e8b7507e640725bac223231d2d5e111841d231d0dfe84f8f1b078601545ab8095022604440f593bd182e0dfc0118b7486ff3c6c1e18b5703d6362c0728c170226427c0888055277a02547d781d103ae481c1bf93b30a5a08b41ac849900f215bc2b892dd07d64e8441390251a9206b25abd09f1e360f0c02a8b571b16383c6b98bc709e213ac6ea801f021a09cc240829a9ae73c6c707909f0786015418e89b50536088c12e86071ae52d5e84f8f1b0786015407480df01ca04e45ab920706fe14b427584ed178e049418e934496af008c111937f16ae006c6ea84f115ed0dfe90384b9221a01e418f837ea13f) (ReplayFast.packedGroup 6 0x2a8435285f9020603ec4ad8fd9075a427a021c8eb227e006c00c801d013638bc02480710152021c146863d006e4cdc5e386d90efe3d9c37b8f2d04160b045c38cd50cba257c4038b9d008640ca160c037266e006c00e8019009201c4054808711d644fc146863d1ece0b0479648f58f1a205a476c46b10ed23ae4768019003a006c475882c91db1ee400c801d003601c4054804925212076a1e85d880e301c489f88ed103a20b2476c0710f8644fa40ec071227e007400d801919521a6475644dd97521f542c5871c80e3007400d801909ba23d44a78b8716e6007400d801909ba23d436b809b1c5e253c5c38807006e4cdc79888e1118a00e4105820f103a257c5c28043803a006400d832b11da01c4796809b0086101c84d4b8599b62e1240ec65d1f224c742ec84a90de602cc40e494f803a006c00c84dd11ea1b5c4a746318f423d1226ec01d0032006c814880b1e2600dc99b801b003a0064318895f013638bc47088c500722f1c043865d1f22417440b85d9032a0b4c2b08abb09ba23b477c8f17206609246fa83d122e6443c2c3863289bb006c00e80190c62257c04d8e2f006e4cdc82e8f91032a197440b82d3118a23842ec856117e62364444886511961bac01c83cb19b606fc244894b096a2c3426e853c8c63026c7178037266e202c789801d0036006447088c5007220fc5c38b850796336c6d491a321ee249c19c8b0711ce040c34784e10f8e18c25c2c01d0036006464b895b013638bc77c86630cc2007400c801b11da202c7898037266e23844628039178e021c78b8b9d213e3cb45c283ad00e23984580834b1fb2201c432820d019242ea77cc01d0032006c4768bc719122e747964c97803a006400d88ed10163c4c04d8e2f006e4cdc47088c50072060c42ac395049237d4215842d06562c1c8f1885491cf09241ca8719100a0ddc1b981c10dc21c7471b8c9701fa04044838ab51df2239a78bc38b072a427c4ad49478c6e155c40b48f98d4637fc2fb848d0a7923ae34c86931d5900de4a3801d0032006c01b913f1e2e23e44754947806e44fc00d8019003a251a78bc0371e2e44fa7c9ceb310f21b3a78bc6932139134e32b9300806f021c04d8e2f0036007400c8049006e02a414690f309a6255c4a7c2c11e5a01c440344d38cae38c2021c01d00360064038832b1e5a2d244764037978e021c01b903310163c4c00d801d0032010c7c9890109a6253c5e38087006e40cc04d8e2f10163c4c00e801b00323f640f782f700ea068c0c1923712be39fc79644d39f2624043878bc7010e00dc819809b1c5e006c00e8019008640dc7ec82f7225e17044af86531cfe3cb42ed82c1076e031c78b84d2a06f2f1c04d8e2f003a006c00c80431b3a0f0c0a8861b018e381c4af494f804a0f0c79680710722253c063834d04161204149494f9f2624045e38087006e40cc04d8e2f003a006c00c88e1118a00e4012914b129e257c8978653206d3e4e04d8e2f0036007400c8043178e24ac89790731fb217041e1895f0ca6176c2ec80c7093e12bc0a889af03da181404d8e2f0ca6202c789801d003600648888f2d00e23e4c84a834904161c2c3be8b5f103e2e1a84ac01d003600641f99095170a40a2888c231252541ce04d8e2f003a006c00c911112be194c73f85db0bb23cb406384af20e64a4a888c09b1c5e24ac87bc5c1225d43ce00d801d00320124043828d0e5618f439a86d911e9429e3518c649017210489f880b225e1a6484ec01b003a00644a3882c90174274405801b003a00642e090a700d238bc420913f128e32a2853c0192845427e2268386a13b210400e8019003617240248bc70d86182a84ac44707d541ce11889ae8e531ccc39446318d9a1b3c55085b5111622ac712853d0c61385e03982af1c2d3ab6756912e9737137c5cd502594b6199c5494e158f0a385280ec0d30bb53fbe1dd8f97168a099c6994fb387e641727d7c3bf0e722044692860f147e210c7c4ca4f1f0711845684df189ea317c44b8597280933767288cd79be21caa170ca9709f2098439a940f250a33741708d0b19ae4b127aec57306c649542f78684929b0e7c4a64f1b818e03a42ed8a5a9cfb269c04d89be9cf70034058910f0c66161c29e4e0f8d321a3c705ca2501362862702ca1d195e28926efca930d2629ca6eacd4f0ee5366e9c59413214d35ce6ef8a929a8f299c32b8a5c9a6b173c58e82671ca534ce4c180bb2129348e2cd823e99cb173c2e882e104b6394a63bd20b1445305e0118e5297bf37d492983788f0f29ac539878714dd2f366d68a5c971f3e4459cc5dd15eb29242578a7c8b1b163416644dd849213743e2871c8e2b097438a49b5902e206c2ab818b1ff121863498a188e2f28bc5cd8a308dd34a2c03c46c58f2643ca35fc11523951ac663b846f1cc517d611980788acb098458a44eb90862a4a268c659222112e63fd87170b5e16dc24cc48709c911866a48a730ca629621b8c62b19350d6639c9126860f14549544273945628444fd8d51139108fe0ec82bc8473216446b85f90bee339400684e6845b4f8c9f0414d85360a6418f823882172e3c54b844b15cd011e02a83c320920094236846f053626d404381cd03ae114430f861b02a221140858239028e011c6cb84ef097a14aa0a3c07916be348a085c0730215043e0a8810b817e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41aa731ce410671331e83089e68c0b1304385410d871637ec4ef839d1386181404d89f722fe07fc4f18e6313d21a6463289ef1b46444c1c0810d04ce331a302c9df22fe398c4f589e90d1e277c8bf91ff13ea20fc0ff89e3081a242c16a80c50c0947fe32b86cf103632240ef83f313c60b5624191fb05aa0fa28fdc32105fe0fa28bfc44d088227dc02e89e29ebb1e847a0917f1eb9335e66b8724a3f30e4c56751f78d9e50fc3664e0d9402383434c809b141d47ae8f286c0823b11846ef8c568113185c1e0873f0e6204545ea8a97261a24ec10381cd228a0222021c0432452182c04a811c98bf184c39e8c5f09ea01f42cb9228a3cb008c9d240a9821a02a404651e381ca0e9c1af4f5d9eba209a8e4cad70bf5471e070808c8f5b1eb49e351b981de0d7a8dac5a3057946c62fa835ca35f1ce466251a7804612746f451a58d0615e42de80970b2e03b43bb519d874a26f489a519b9526234453a518f844a1c242f19187878a20428becd73102d458ea07872b1ca647fca034d978046007c6cb871f0e09403e94a8a0e8b43007c61e900f0b421fba8afc0d50f2a177406a839d00da1bcc67c835103323f128a6c7c5266a1fea8a5c6d70dba094a8a4c683035d45163ba859d0ef136663ee8d98a27f172c2e4913d8eea1dec2b5854c8d8317343604dad8bee17ec3478dac9e8f11ac1dd8475078e3d1c1f5513187562e42897c61d078203a40ab51278c3a0f1c4084bc980d22f24888c65314e943de3498c56a1e72924878cd391481097e62b88290d26097c59c50bd949229042828a429f133e245354bcf892e2f3a85dc6bb0031427e1919366a13b1a7ca19509ba6da2a1284aca5b149e4bd426c504587524dfc118904512762e8c300811ea08b0ea449d809303ae4caa0f7d36f03dd407e15b83ee8faf1f5c218882e80e3114422780709ffb171c2e2808d0fbf131c8784265803209943e987df06213ebe38287030466132403c4fa193ba1ef44eb4d0595ee1cac12d8056977f006413581768f6f1ccc3db4b1d85c608da3dbd3c928291dae3ed890105190a1e2b58d4f0ed504fe09f82870f5e1edc3d1807700ea46bc85e8d048f6f0a1c05d83b706ba3e8417187b695cf205c54942878e7204fc05d87af076e1df420d8fbf050e17449c68b1c850f1ce4234913507e60edc408884108c20a1c2f9861315ce2ce47d78b5715a21a4c5df4b578d26292a59cca7f0d2629aa573c819149229cc01c8a58850f37dc40c9192827f095c1f987af004a02ec09f8fbf050d0a2e80f8930850f1df4143881915cd0a1e3be8287018e3ff45248a7d1d5e082c94942879032296212bc3b723be037c12b90b101190a16535825f9f1228fa12bc49b076e095c3ee828506b9095e05d828b0e4a1cbc39c825f050e095c00c4ae796722962145d1df0f5e02ec09f8fbf0efa1ee43ed87df00320edc1ae81eb01be00941db820b044602342e7828b090610a45738b5685170a2c8225073888a0fa281bc7dd20671f7c00c42858e4a0a143974f4f888a00625abca4914fa3abc52c4ae7905e29d41adca5b0eca0d6a280c82d152504fe03a8073083603940e187b6817702ec09f87a70f524c1209fc3b7083a0d7c41f80bb004a10743d780e501be2d7c5ab808d15ce04fc2e58ce5093637dc395825f1ad601247a7413f8f5e02ec07280df16ae02342e587af083a210c05d83b7107e03945af80df16ae04fc0468ae7004a173c1ae8df70516120c30283eb1e9d0a1e12f8287197e006209fc0df011a2b9c1db846f06ba00941db828f027e05642e58620827f0edc09f81d70a024282573d12d226a4b44789811501e610a410591f915cd40a65488a6519a629c2573cdf71e2e20c457350178e4e503c3f74f4fa3ee4ba43b240bb8176173420e83b706ba088c360c5cb011902ee7a7912d226a36dc05d86c09e9f20fc3d7841d076e4de41af80c701de3d3a7ecc5d10b9e02327a7cdf71c9220c42148b65241e254c21785db1e8b194c50c4f2d883a477a724c9dd144a311453447af876e171c3d7841d1c920d7278bca6b193a29ba3d7c0910aea171c65083b71df2023c12d822321ce08243d7876d0e4e1cec02c90169e2744f489a4ef9876e3ab61af835d01c63926111808f8b8a0236046808e9c6335cc62b4091876e379c88686e8811f024404780188ed71dac3924e2f8be2189e2e086269b532fe45344d6794ae19745384cdb8d4629ca64bc09b14b92f1e35c86bb09ea502400c4b8785aa0c825c2c02300ee15d46f44ae7867229a254bc3a71cc526be3498b530c7a414a4afc32d065e213c29c8dfe92b7080c13549578e5a253e24385dc920304143bd48eba50a0b841308a9715ce075c1c248e1813623843ba87731ace01dc6a748e181361e8c3d28d4f1ace1dea462c03d007e23dc4ae463d905a0bf441845e98e822e822d6ca251ede285a22fc45f0031156e67e85e921c90b061d4835e8153125c381404988260122043c4291cc501267249084808737bc91440398ca6315a01bce5309361caa00eca1f084e286a00dcb5f0dfe4c2a00cc01b003a006401b895711d620fc89f4037808626bc03880a9003a23ac89f8019003601248a4873312024a443dc809b1c5e021c146863d006e4cdc47088c500722f1c3c08e310ff620640cc865d0ab616b44af8f4f25d6170455d8315225e) (q (ReplayFast.packedGroup 6 0x288c3d081cf1c8133c61d68cf09c97025c04982bd0e0d39061d68a6714e6426c19c844d1c812a7602a8a9c8c8f1a9481840e1839e1e843be80e10336171c3238e4aa2fb313452e511994e61a3c5334e4b878a11847258817223247ba725c461024e205c72546478b8e066c39f80e1039e1e84662864722f9202e4058a74a2fb28345398a591cfe276a84dcddf2135191e3be87a1039e171c323505b94ea29b46b08a5c8b8f066c39f85c70b8a463c0464abf878a2afa16cca0300ba28b20cdc7a31f7e210416c8bb701c21e940cd85c103fe42e49924bb785b21e8442080e10f4a3efc3d1905b176e066e1d784411f5643ac0cd91fb090545266fb882ca0b71df43d081cf0c8d202e4058a6ca01f031c7c84f5f90821df43d08911839e466a406cd550d810b6616c87a101c220345068a8514464fd44fa480d90821e8416c81cf0efa466c7af86469017244451f464788c2205a16cc8410f42073c07087a30852416c16c880b0c8e43ac6aa91f890170b6482d8429108203840e787a51f7e1e8c3d0864721d647ec406819b07d5191e230929285b3416c214884101c2073c3d187a10efa0b646d086c108ea355432342d9a7de1cf464d8e65097a02340628461201e0b64405447f92e611fc23a9148a0b745f439e8619098e4fbc2e0905aa2fb21040e787a10efa45f45429387180e29228bed2db22f94b7676f8c0713f94b6e40b865714da3584961c5c114b94abe4268708a3f3450424b8e64a3df29cc5338ca5149146f622b8deca113280c8848a2ca0b7015c7da4bd79e0246f42fc8be301fa272a3f4c22b276e37b48f7827081c32104070408f8b8e023a070c0e10f464e7420787a1039e1e947df877d17ae0eec1af87e907d610a4230896b0d8247a457340e19f7e2f5c07050458d2629b2480c69313d5218e34989d081c31e840e787a51f7e1e8c3be939b07764c3482d910d260a0d7c23080e1208a205c5498a37150a27d44ed927314460cac8fc43e787ce299a405cdf725ad073e4058ae91016073c22cc73107761162405c09b0f4221120e7c5c30f424a8496181cf151e28d44318a0a839f026c3d092a1039e2edc3be87a12542202c96088169017026c0e781fe8c8f2edc615924e839f073c8448fcf0c8e172431146478f42026c0e78fcf0f4a4a8439889010efa191c40592db0c264abc96e4fcf878a3f3a96eca93235a49cc41852afa55e28e48128c89141d4abe40b8667244a1a6495752db84c24d8a844d0892586026c95092192112073c3d092a10e624b6a480c5490fba2404a0752db81362edc6de924ea1134b0c0e787a10f4a1e8c3be908925b64bbc96e8a8ea5df1e84950877d2699266e04d899aa443488405352dd8b9240ec67252db941a30ac4ff52c381361e8465d41cf81361e8465d81cea577319434e8f552139073e2e192a10b92073a957ca5b255747fc41852a78b8636e2950cfbf02e63f64981901ea51b0ee49a440a780321f740534049835633f433b80e305ae01223b5c6930c650b6e16d876a912310d463988328aff17dc2ec86cf0d9a3f0c0f3857f1122345427352658d9e19449be5243975e432a919c19103321b3a911c7af0df944be1e38b9e99d708ac36043c18b8a19fc67e87a919d60ab48a2854c824b016c89783c10c3a32040e585c70b8204928e5c0e9248546ee30e8810a35f080c1374425884a0d7a879c7311b79383e1da8115178a1b0261ec4f5187a1b025c4c3c51a492ba62e180688ba3183c8c3414d982e05322e7ce0f142d08ee2e1823a860718741e48fce84770c0c03491af00d20c0c4a180690136210c11d85cf198646ec41c85d08b9f1ce413085cf1ca5174661590f2860717442e780690e72026c0468b8904b62ba439387ef0606472c1e29418a397026c03487391712096c39387ef0606016491950bf947a297c85f8a62a1e728a452d8a15283a2a9a684c0751a124cca27cc4f90e493c56185827084bf49642e085c910860f1c4208461173e3c548e5873104be4dea142cd3914a1097e14290f308c2097a8e5c46114da2a1c34993be9e2b172442188410b8211842e586c10e1e3c54932826326b61c3c230825f21793c5692c88410d7e1c3c1e38b9f0b92210c2e084610c2e1734360805b0e92472c08992931e2a09c400c928d24464a843498ddf147e4a8e67a8a6ea5431c3c7b2528d856e4a32949c1ff2412289c87b8a2ca51b082437f9144a4d70064089860a8d7f496436083b50d7e2c2c02d46bf8c2e17042e683b50d7d17fe1e285fea4b321042e0928d14b6172492c926a964f0c545938e98a51b17242e0928d24164a4c92e528d8b921704420926b251a27445f5929390861182948c7cb05994a362e485c1108249ac93cc6930ca6315c73f89ca8bff1b0457485ff1f9d49ae50189ff13fa48ec50752658e7e4592930ca5b24b329d473f89dc9e2b0ac422183f11e2a0fa2920d3ff13b93b1e76389da8fa71b043e9913ea3ab1f843f180188c0717342e586030d7647528edd1db09f630fa909d21314a944468888a5aa477194c87b52378b361dca918c96b0d81484e4eb8a6f1cfe282258ac25b162913fe27f863e99e333c400c520b8d26293a8ffc95314b51926508864914513b867708a04822f28e41928a0e808b045c022517f8826417c1f780bd033a012246fc587054622bc46f80850d52) (ReplayFast.packedGroup 6 0x201c31981b5016e2fcc1ea91529a97198c6a55313888a05e41f553118b4e1362855c4292156334a977cc3f0d814a66360875b1a154a4e0ff827296130cb45844a9995321b028fdcbd521bb099c36050558d5a43724afc5c314e51d6e224844b00311d4e230838b20aa47ec3ad895f151629cc349875292bf4854230881b066a3cf4759895f0f0229ba4afc2d309b21a4c2ae8ccb1ff23914217895c8eb7118440b9215130a26ec9398a23151629cc1e58435086e377c7598c9512be20b4317875b100d47ee82a846123f6205c5a38a72a3f7415441891fb0d261e1a8fdcdf724161df423085d9093e42e6675870aa0ab11845499211102d3fa63498dc68a03377c2804e1f9c3e074449f4e1f818207440bf48f991f23bf40068e1e97532fcc362821b0df51f565d487d520a926f64de83809f8f0e4419190469f771bc47f44c7b8bb6176475d8fc684e7210c51b92ef2532210c51b827321721cdc7dd4b418e6e31ea139c2731452289c5a091faa3d70ecc4754b41a1721cc48f58a111682210451c8a2704e648ec5144b41968228b28f5d1eb04e628a485c8737144e1cc48fdd293145d47ae8fd91eb24a628ac4208ed9147147ae8fd8367217247ac957c61309ea010c7e78056a3d747ac5178a2704e628a4949d2ef15a147ae85c91fb18be09cc8f590b923f6317c4e48273145227ec94987090e0a15d49574c5f9b42317c1e28056a3f747ec7dd8a2f04e628a497790b912864c2e5688a269f7709cc6de8a2884e7210c97790b926161cc413983c5108225fc5ad8a39144e42045154273a1724c2c3988fbb25de015c91f8a2704e616dc1d7884116b64c4451c523f8e621864263852d0a6213cc93e4273a61648fc7dd90b90e624c4c2e082729f7742e430e92ef078e210c5a78fbaa62b0c0c4bdc97b02494c4e1dd8841217225fc51385b725de28e4421930b0e622d6c988c90f14554c2e9778fbba53228da640c3a912fe0c0c30e8fbb00b611ec6405303811e2c0e1d4826716054c061d485c1011e35bc581c38116064bee0eb811ea5df47ec9778a290cae170c5164273945630d485c87b90e4e08f41394235840608d2977c5d510864b0296dcacf100a3162949c20b213d49f69f38ba0a17328c485c8069247e32bc51641b3836628da85cca311082170485c4153a742054a8fdc843146d47e6513892b14551c4e402871306ed47be33b91cea3bb16dc603880321820bc4436518f8f2a085c75751658a8637a24ccca2917de31320d9c91d0ca6176c40d81950bb2205c2b0899905a62fcc4448633016205a40d986cea047408c8a6c22b011d42de338901ca063099c0224faf8d3e406c3674f198d3e42da085c7350216432a787c329019e0d32763cfbf1f5d3a9e2ba87b49cef1ebc7d44e418f0239d26b7c267011d34d699393d696eb17545ba4cf3900a47725ebc5f317ad339636b914c816700ac05948ef813623ba16dc7db05b532ae01191649683172469a46418b9233921f2c17507c90f0607183c08303170c679417b8fb61dca071c6411fb10236071808c82e305c4046417582ea023208cc1190119037606e808c81bf037c04640f182f60232062c0c5011902fe05f808c817b02f404640ad815a0232010c02101e105fe010817e803f007c0c0493f803e05fa08fc01f023d196e4fa8cb3149117364ed89f522462922108c211168112e627886150c1510fe7df914484231b042e6809b0236084422b8f09040e3c646a2421184221b042e0811512d61bac21f89c913f628a406a85db0b8228a404d8653145910fe08d85cd022a125407986c103e217042e5844d10760e04610927d0f7244743f0823d087e281c5b18a08887f026c21f83250972294c4ca883f285112e61928b0d12fa29bc52a89f112722bfc78780d517d62fec891865b1c5910fe4e289d523a6275a108c6010d82170408a896b0422276452b8a0b01aa026c538883f1f222a3a108c9730d7d069610885c10f42038410885f3150a073c53989bb130a3efc0c287a30efa1bac52c84610bb2426c41481a5085212e43e387c51ade1a3462b86cf287a06dc6b6843f15420cac4648aff096912e62ec89bb130a250437587fb0ffa16bc17784b90d9e06dc43c886b127e0c5c4fa44b98ffa0bbc3fd85af180e1a541638c9511922c3c9e986e1097106963d08a59039e11843418a73130a25047df81850f461df465581df034a07b436789db1d8e1a3434a893f141a27d472087fd062e3a9a655c7a1039e29cc54785db018e26144a08fbf030a1e8c3be8cab17d624fc50689f5221a06bc0ae8e770ffa0c5c18a8ea70d2a47da73bc7a3221a1e840e78a731c821a343194e419ade11ac9ca4cab8bb6031c4c281850efa276c6558a4918ae16dc603858f0d2a4e9a655c6151cee288c6558a0d18060c8c0798d1d1b3a27d2655d10d15c30ee49ca493f97d6176c50680c7249508463d081cf2232299c10889db14e62a144dd89410efa426c49383392342311407980fb01ee288c5ce844d1c96283473f8a591ffa27d41c4826d03e2241c18a8caa84231e8453380e1151e2a140e78a731f7e446472081ed0422299c54289bb1282249c5838339234213840798ae1127d08464dd8985128229642308210927f26ec4c2894101ce186c2639449127e05542f889f500960e2c32888e704fe1fdc3664e418f42))) (q (q (ReplayFast.packedGroup 6 0x14440448df71b7209cc81892de8a2320b404442c188523fba0cdc51707763684160819b130e0222160c73d0a2e0eec9bf8da11086066c9f78089092601a46dc8b4f04e60b0466e85111fa24be44398c3714cd21ce4398c2b13ce27344a991d7142921ce5538a1685831cf41dd8fff04660b0461988730ae21ed228bcbf903364fbc02b80890a2e37c44c3c4932291145e421819b0112145c8ba8a851b420ebc6e64517908611840cd8089092620b4349847f97da29ba0cdc19b17f211fc0cdc73d07764dfc28b819b0e0a1c0c11984c5097a443488480788a2f1cf41dd937f169e145c66e84ef0a22450461945178e7a0eec7ff8233169e0b0461988730a2e4f9c3ee8e5085831cf41dd937f098a12f48868079238e0b0223fc73d2376250c23f83af187a4a4c5c88987014a1e8c7d5447f9286210c39e92af03fe09cc4c38c9b1f7e399466e84bd0a2205c45a78f4708fd46ee39e819b130d45d65398a6701322a2a6f8c73d1be13d7e537865d14a9092e0e7824b1fb134ee69d8a4c930f1c14381896f098a12f471144eb8bb2127c36693970bed0f1e9e887a127421c0c23384c5097a025c0768e228113210c04483c712ee296c39e84eb0e06409457144eb878e3d7c44b43c789d60f1c53f898721e713ac0348ea2930f022439b8a7f130e210c8939081a1e62a4a4c3c9dd1086225c4fb9081141e0e6453f80891526261c139917512fe11ac23a91a59aaa023a8bacdb91d45420653f80892102210c1dd8a9312fe43ce3c89025102d420653f884315262ba4751cd3914e938c65b48d3296b30eec2258b59199a38c25acc3bb070a24ec1018b589c63047c9334bc992561d621e3ca7f102621c2044c08910860f1c525408981122ede52d8a4b10862a4c812935b21e62f2452d4b9f893e3d02438c79110e10f1e2e18e571c6102266e89081108646ec2ea861700b60f1c5cf8b4f112e2edc12f8089087e175481283c70c2e2d3c0349211112e176478d849f22ea055c751870b03da0bcc03c85432349484678d911e887f185c1e38b4f251a01d421f51bb8baa210c812935aa103210c840519b991209ca840d0810b82283c1dd902514b648c49ad51418f463efc8869109a38e48f2840c33524b140c61d48b03017d074e0e9893e9cef023c15b8ac1203d388e3ba87790b3a1532229c3e908aa114c00c4977a7de25da6e8c5c114b5330e8a68708912f330c52d8843112d25de4bb83c500ae164a07dc0fb01ee2a8a661ca8d1086330a6e0c5d9093e2bca661cb7b152521ce1d78e2310e613bc3ad8c8d07020e0c818801898bf210453a4af1812e024c15e868a93670ed48dd45ff908617fc42088430926225e549921110e3170c8cd47f18e12080c73245ff892621045468a93204a2fb227cc88f02d218da249ccc3092613e4893941c89f31ef466185ff14c613e440883c7092517fe3de85d50926210c93488290f72185c44b8b77078e264c5a78ad10a2913e62ea84930f7a210c30f8b7713264202249c7bd10862a2c93489b3283a264c9b38a630bfe49a466187b90f7a210c54588291f4226cca0e84931dba264c9b38a6309f203544f883990fe236cc62f88711962080c8a047f1989a44243f88a6e936720a42498edd1f421ef44218a8b127225f43e589b300ae2bc441c881908020ffc2e08a630d3247dc2e18dd095e31ef44f892690f72394491f84d516ee39646e049b39052124c76e8fa10f7a210c54589b3127225f43e487cb24d20f142e0897f14c62ddc34c87d11c65124e3de8843151649a466187b926da39649a689f109b229bc11d8ca11ca208c42498e7715e14db666183bb10221ef44218a8b0c261864531941d13264d9e48787f318554d364148fa116ee01349a6534f862e1e64616534d8f7a39645bb8cc324d21ee46b8850ca6871ef45374cc390864d34398934319861ef49a1809b269a1cc428a8a8b269e29149b385c3259d4d9e56885c314a94d0e9a6873110724d0c5458dd1102d4d0e4209342a6c70bdc50953438f7a4d0a98dd31b150d4d36934934d10824c6a9a7c73724d24d3c4208a8ca69f1cdc93487bb269b21045435347950a1eec5455343951a4c6c543873115261e048cd8cc381364c6c54387370b86026c4218cc29f134e1c54247179b7e2a9c38b4e8f8b9215f2579c7310e0515f6579860f0c264d0c2be8f89093e4d1c3b288170efa3a3a9a3c5b709b115f65258f8917da34e42be4f898bb24252579c613147e204c3078f890d7e0ebc3078617246115f6349862f09b2315ca1e84890afa12d4579853ca68b07c436053438c1e17246a453418f7a1e0a6d5c3b91b554cfe6b583eca66f1fec40182c905e22ae20fcc1f9100d4cd606d800b27991a9635086a51929164e263873d0c3214c4296859324f9449629e862e9e4f4a9c13945ef8e5e0e243f2845e884733f421185ee9777448c5dd8cb28bdf33f4119836319fa08cc3408b5f0bde1c2a6edc68f1e4e0ce260cc7950ded16a634886550b521b325fcc1ff0fe336e413947e99c322a2a21fc6c104560adc3f48ddb087e1fc24e1c4df17f230644e140bf93063f2405f912520fd4bb697689c5072627e2995c9d101aa293a01ac03504e54c96336881aa63b0cac9e55319874e3ee28a9c3ab16172c2c36040b78d1e195c40d82d3016d42ee35c90ba816f17e491986cf1e7a) (ReplayFast.packedGroup 6 0x1c0a5f3c9a7013617444a68c8901121cfc40983350796409430e89dd17ce28941c78b01041645440e7870497cf026c1ac8088934f17441fc881310822d624a6c5d1157e210404445d1a52e1742484c08102d5174648483f910523d4c58f894d00ba1cfc2e885c320b5253640988291ea629dc2e08d611bb924261fc8f53163e24242e18a6a92133d4c1fc8ffb0efa1cc4382820b19c20e2c5a785e315e523ce772899f1e3e170c4d348a38dde3dca2c2c6fb0dee12b47d38fdf12a60b2c5f94553891618bc2fb8553092216143ecc4b51cb6139a3d4c6191a991d661ac80688bbf127c2ef45ed81362a4c4228db923350cf607883ee84ff3ec42ef836284830cf42ed41b98b5e1a443664181a1921b02094ca5b0bb61d3c548870f108a107452d80c701a6032c0948a7f27da3ba40e189f715c6296c4df894513123d047d18c33041629d45258cb318ae378412282410d2a1a4418b8ed28253296c06580d315220e5c4df8945131217b440286dd1fbe3b6c2ec86ed1f8a216c45188bf11e612bc0c08d77062e452c029837706e604d4094843d22e616bc36a41818ffa200c63985af0fb1009e52d8a91108a19443328669222206e420e88270efa018436b86db0db22a1c54680bb26fa1ea43d389f71ce625340c080271c62175c37d4027a222172451289dd14d23924364802683030e8c0c041b994b62a44507827f0eb217740dc88050dae3eec543838b240a0e6c4fb87f98e76347a3acca5b0dd61d942ee427f941e296c3348665137e25144c480cf0bae2ea47ef81b9837209fa2f6c1b904fe296c37580e30eca17620dcca5b108a01843be86eb037210740718db7104e1d9406386510bc106e652d8061152226fc4a28989141e06e44ee915f17d506e65078a5b00c21e5437589bf128a049c0dc8a4b0eca16dc57e850f0432013c87685d883730eb40938a0f14b62114030877f151a1e4c3ca877d0a0606e42f689090ff244443ac85490ef2081c1c247f994d23b9c4df89451236360c3fc4909928a1e544df8a5b0efe2a343be898912123e6c63d4909875a1d6c3289111130e4c8c90e47f994d233ec77389bf128a3aec2ec86cf095237dc34d8d411a6a2a1a3accfd9222117b61d68f25161648222acc4d101ee34d20dcca4b01c6018454880f303722a442e18a75094f0ce40c141b9941e296c0dc93550df106e63ca81b914b603cc50789bf128a2624254827f094e175c8af86691d0e2774469811514d217e434b85fb0d8e1a6c76084e70f8e43ec1768800894f296c4df894513123aec7ec81f11dce3f1213fca0f25ca28920dcca5b141e26fc4a2898922223aec7738be7100d038e42280610372296c3be841d104e19440718adf1b6d038e52d877d083a209c3288795152225144c48a2501c61b3436787f9094e48341cb91f704fe27dc1db939484ff091413f827b025e3f92253ca5b15c22772071c77d083a209c32880e313ba0ee478d835e81c71dfc546877d083a209c3288795094e038c53a44a794b626fc4a289890c5637dc2ec85db01a6032c9a28fc483732114030877d083a209c28b85c10371078662c824906ee0de41958d6c837329d433f865114d237dc49383390d9e1b3426a80f303be169c0dc927f1b6e024402b85ec8373186c6d540618dd6211437b86f50416127c0dc84a70b4e16dc2d78a4b0ab20184507841d24ae27740f286cf0eb23d4430681e08eb3211420e925713ba407452d41e186ba0edc02b85290a6213d43a34061937e26247bc8a5b0eb217043158061137e26245348df7124e3f0c3678cdd096607844918e68894f129c2acc6590cd24da453a44a78ff6200c178805f0dee082c4df89890daa1b340f281e12182277404288b506323f84507841d07723c6c1b241b995221bdc10586f5137e25144c4890900c615442af84a70ab23a5ca1e86d5100643040dc82f110f2325404288b506323f84107839f04ee283c42791cd144a0cbc07a837692132a4437a86f7137e25144c48da90432086c99b8e6514b630044844e658b6e25144df88651196175425984870b8629d449381829b532a4437b820b0dea2114507841d1cca47145128f47090e36944ee85c11b513d1e105841d238a28942ea89bf128a26247a3838b076e0ee44fb89dd042e240c432832f01ea232c1bb84b304ee30b27a3c20b083a471451285d5137e25144c48365018e03a47a389dd10ca232c25985b7266e240c07a91229e8f107410582bf0592085c67e87fd13ee209c3d783b726360d94075937c9ccb2114507841d0dee082c7328217212e27da732c6f514b612a4507841d0dee082c4df894510ca201c4a2898912960d741d18a249c63082c4df8989018e0d941db83b913ee44ec4ee4df1880219b440f4dcd88864ab42a2933a9b07215c0dc8d829ae71ccc0904cdd89ce396c2594cc98dba326e198880697cf0c9c7e285d88f071b644348865115e213c2448be70f05317642b8865111e213c24481be974b08641cd8ba518320b2c7ef927a96b335cc40d8a92930f323466449538322065409b48738046388a28bc677104d1446249917b19aa4be205fc3bb033602fc39b80691086098c23093c1213502fe0cd884307763174408861f017e01a4920851116b23e5c7188b608a2337dc6ee8c45153d02fe0cd83bb1022187c62e85110f721c9c5b480be8a23)) (q (ReplayFast.packedGroup 6 0x255403d8b2d1acd01ee00389550012262403f8981007e00f4647839112c22cb44ac4007a0de01fc4c0800512f2001c1ca839f073625744a891fb12b1001e13a8969000e257403d895907a225448018961001201744c443d1807600f47b8407b800e257401d803f04fa082c1d18871130a0f444b4865d20ba0fcc56f8364800f00ec01f827d0012262401e8c8f11ee25641058961080e00ec01e83631f1e001a004c96900fe260401f803b007a2a644aa8b4112b223fc004895d072a01ec4b2827d041617642ed8377093e12bc063832b12ea2584385905f18e901ee77f896d000a25e427a800912d22d044ac88ff153201ec4ba873319ae08ac571870880f725a403f898115322554004895d072a2d044ac88ff007e00ec01e827d041617642ed83770de6031c195896120be205c4c24009807e2a644aa803b1dfe25b45a08959001225a4002897900f62594668897504fa082c47f809b12e2176c0638d3918462612668c4f500fa1ccc3f291372829002603f8981089a002263ac3630efa33444c24b419532255477f896d00fe26040028979073603344624a9992d200144bc8eff12da25244b2803b00821b048b3850b12e925f639d8a9892931cec27a8a9891ff026c329897080ff41bc421807f12ea23fc307861312ca26147eb896891ff00144bc8e3b09f31cdc4a18b41255d01fe03f83af00fe0e2c6b383bb00fd0f462e4897080ff368471d407b8a0638ea004c39f072a360a002c09f000a00fc01e88ff00823504993871d18ea262440287b912fa026c41f8971130a195c468881b0efa1e5c3b985330c6e18bc0c5868d1ff248bc1e88ebe800f031c0998950800b027c6a08989013625c441f89850cae01fc004800700f6001447f82d111a2134c6bc8d530f2e252442b84f89b07254454b895c9acf23144ac4d598686206a6a0c03f00824b3266dc73309ea1cac3848c2f84061b025e5c09f0bf204045b588310c7a0dbc7b54bb78ca629325ccc26123392b965148a3720ba28b24dfd363147926ee15b82af02ea05b42a18078934707ac6358d9c933f336c53349378b9e20b2488c47912130a6c14e825b1e5119be2e793ea8c2f19bc70840a38d82080c382409f8c2e028c04f86d513463d344cf86531f3123ce20391de91df05c403c48ad84461b02451c3a515c9225e8738223011d185e30b809f01461a643694871883a471230bc617137621c473e48758d263d92438c6571e791abe06a8bca8c3f30bc7cb820304da025c18284528c2f20fc4df45eda7a24c7c3d687a10e064e841e38567243e33f499945d18ad21de22e3c4af0a1d158e397913907090f7e74a8318850729cc5958a66831b1ff41bd83de82d737340b585450a9243ac989801882d741f44774089811205ac7e7818d112e02241418a7f0e7e171c382834f844a023a141c84315263a8c2e1818d831a05ac8c38088831b022439f873921e629fa0b5c34f0626210c549816b0c32292c0c68a7f0f2230b20c6c34f031a05ac44b80890e72210c30c860f0ac62bcc38284c10506394a2b1c77d12210d3e0c6816b01120f1439c86190c3a016414e829b0406023a0cbc73f1da106360b58897011206346a08a7e831b05ac4218871152505ae0b58a7f108642020b5c089031a210c549816b1732283a0c6c18d0c2e2eda0c6c84300b202241e28a5b152640949ad873f02d6283c44b93c3277a04fc7d4416b82d62edc40990250e7e33142f6926082d7204c30c861f204a4a520a1c2d10ba223cc1fc83251ff6206c6b287d10ac6050c2ea816b0c56198c0c68ce1069e00ac55d885710d221fc4579335073a26045488d5914ca2dac79a8b66831b05ac1fc82d10fa2206c7fd856311e6198c0168869113e0c9419a8807126e228a0b5c2d1066a24dc0b581971ff61e441fc881b0fa235940c6416b8ba23cfc0a1c8f30ba21abc49e82d114ae0f4c43a888921b62a446b383f91ff60c944cb8909069e033c0b5880702860f72357cd6705a23fec3c887d107f2359440d81970d5e296c4cb818d921206349418da903ea415c4564909805a3fec1fc8d8310351abe0cb802d1ff61e441fc881b0ac61f446b288f3064a436c1e98869111221d444f8da902d60d2c1cd821f001607d486b416ba1b63fec19280cf100e05ac0de86ae832f0fe4168881b1ff6158c3e88d6511e60c9419a8ce1069e0e2c1cd839d0056065c086885710d22194447887f115e4cd406788070d5e10a40a18989240a343c8328a86828710c4219814320b11abe91386af1212050a6b3c3f90ba20b4440d8ffb0ac61f446b288f3064a18ac82e86631ace296c492885710d221fc45789971b5633841a7839d266936ae1fc881b0cc63fec6c1c56311e60c946c14da987f20c941ee928305ea3dda6c1c89d100d35662e08d6697cf1b5c52f4aa3930224f455142d187f22c7c409809b07f2206c23085d50ba237cc94b8db11ff6158c3be88f3066a24b46a982d107360e7408687991576219442e88cb0bd2013c51f89a78b6e3562168c09b1aa624b440983f91036118494b8db10baa3fec2b1877d11e60c94580834b05a221a44328bf3115e21f44448d6514de4cd47c09307099213049648e228ba317444d3489d85a22274451494d9e4217464a685d101364a5c53f494d8ba225344d3809b17ce225c04d80690112350639f80e10bc6) (ReplayFast.packedGroup 6 0xcf65188a2f1906278a188c09f000a0cac5538dc7085e39547fa90470b1e387404280b5115e201c68683e1058a1d720d9c5c9003504e630a860b02720d7a0a2c01b0b920cf420e801b0c2a00941dc8809177a0d740a281390622025c27884b912b637bc2ca85a30a521c040d94311867a0ee45de8139083a0d740f58025003620fc30a803f0d86006430584d509ea13b42378481235e037c1158205210a0c443dc8716867b157c01283b910421eb43be801b107e10744048bbd06ba03941718b5f260a43d42ba8571067a149c27a850b0e5d149e105880919d2149c26a86f71b7e2ce47b2455f804a006c2e0883f083a0ee44048827177a0d74072868500ee15bc2b98569067a157c105801b004a202490e852709aa13b406f822b1b7e3d943498f168a4f18542938ceb0e8d157e20e80250772336c27a90f51d261cbc3bc850ba0220c6c241433d8c2a025c278895b0a4e14a409d84b90b4633ac0d9c72f0e8d006e00d883f007e006c19e80250772049c28181b287a3037c1af41b38136118428583d10366101c22383e905fe120c0ef86ce85ff0bfc5c343d1813e026c230833522320f444948a4d14ba176c82e89a5032a0a547fc43d18136118419a88551036205c14a83d08a17027c23083cb0656157c2859119102e38041fe87970e1a21545a886fe90ab1a3c527470d813e2152285c09f0796157c19584610a16205c70083fd0f2e1c3442ac929149a1bfe03288cf0dfd1c362fc8b951315157e2308ae510364464285c09f000a118453989f514ce250442a8a5887bb101c1af433d81d20ee430d8bbd1b4a4434261808f223e17c417283610a4615a49d0865107e601ec195855e80f7201c40d943a8037142c2e1850b007e00241dc81270a06006c03d83dd067a489461b899286df1a645b8836f0bf1122e04f8005065e0cb440288e70e1a1da219ec33d09160cac9ca855f87e6101c40d8a3687bb140c2af83f3221a101c2a283dd067a206c245832b146d0f7632892c1065610bc6e383dd0d1a0574327455f8abe293419e869917824b0464f8fd88abf4e546278809244a2dac6808b510a06177424f855f11f20cac960931312a223fc6b992a10e0525461748435003220bc2a487b915da3f6247fc09f000a0cbc1968c951542252c4ab84a9282d23e604f800516d634045a88ff5100e3b1443688591542231c46b84b51db61b5c0808f74918b063c2bf448b813e00147fa90471d6621b4463848b14ce30ac37fc5d91fe23b142b084b48917027c0028ff5208e3acc43688c7100e243c5a885d90d32122c8048bcb09690cf65268a591a021a6437f407b807e142c00d841d00f61eb43288821158a0cf44628a4d178228a2462c41d15c10cf67c782af044e2acc19e47ad883a39cc9be407b800a142c20e803f00360ee43d68a63127232f45e081030d3228cc7c78bbd01ca01ec5e58a788f5b107400d87ad0ca2209c3be87bd1fed1eb600d83b900fe176c61b8a4c8037006c65d40278ca2009c7748a7e803710741dc8809118a1944013882714fe006c3d687ab260923161dc8f1b17791bfe002863d19963e4a0d9ca2d036628a2285c03f004a140c2858df70772049c65d841d0dfe3e3c5de80c701ca231447c88f38ca223ca47cc82716be20c4749937491e7176c81c8a4e918b444478d46ff813e00146fb86ff128a27dc53a911114b629a451c88559c062c1442a857e8dff001404f8dc7106220b431e8a2d145628a421b87c90f7a21647ea88e311f1142e1dc880901d2423a1e8c09f16a20f420c5c3db07c2062c78e43d1a00e3fe201fc03f14460f4432b8c770b8628621e8c03f1446206c1f983b9007e369437f403f883a0ee401f8a19177a36940638e071429010641f8a24807f009420e83d0801300241ca8025007e01042858a188dff285463b93948a17026c404884507a30ee45de835d01ca082c03d8a1b1d26327450f937d15562acc562822701bd010600483951b4a28541dc86530bb60104511807f818e2ef203dcb5f232d01066278f90807f00241ca83f3083a288c01f85c3163e286201fc009072a107451183f318ee206a01ecc85143500ee04f86670bb23fc472688171036158416992508013009400483b9007600f44f6807b00fe27d45de835d1ce6031c1058227007e2b149be8040807f009401f407f807a002403f414b99a60dac5b3407f804a27b4642866713cd01ee01d83b906be037c0638025007a27b401d800907720d741058e93163a00fc5598041993a27c201fc9e71c0e27aa01ec025007600244f383b910120d741af822b0466031c07280df260a00f486f803f0082048437f89eb1f22176c4fa86511a2501060a389f51f223f644f5403f897a1ccc2778bdb0a4e052c295403d93c20cac1e5803d13de00fc58689f0807f1e8c2a193a0807b1ccc2778cd680770024012841d13ea0fcc6634009804a0ee430d80e91b4a2ef41f9910d13ea130c9f285f0800b00f40208ed70b820012003cdb311a10016002807b12e900164b4807f1302142c4a8800712aa00244c4800512f200fc01d803d20de0f444b2856512ba0e5c64788c5026625844ac80c711e501ee0038955000a25e403d906f075623aa285c969000a25e4003895520de25244b283d112ea0f0c475807a87a300ec020850a80f700f40048989007e25746478961000e)))) (q (q (q (ReplayFast.packedGroup 6 0x28241c88a1e935f1ef454449939ac60e0a3c6c78f0f1a06ca4c8ca6523321a3c04d8a7082c337ec4f98161144126261158f8e8e2f20141ca88e70e2e31cc20c49859d763bac1918aff100e2d7437184711a0218f420c498192ee066a4bec47d111d212e4258a5292f32f9c5304975a18e29da46dc6330c5e371c46d497188c606ca4a5c35703650de607e839306f10016002894a831b00145e5409f800a027c0c6496d813e2a8a44ec09f1139161604f80050b09156604f855883c3001404f81e092d3027c70d4783813e00143c14965800a027c62e4961813e00145d246a5800a027c35240fb800a027c07d495d813e4cda4acc09f1751255e04f800518f52556002809f23b92546002809f257524a604f8005164d10e6002809f0871237e002809f11bd241e002809f22bd1b1604f86c4920700144d748ff800a47da47cc005013e4272473c005013e239a059c005013e02ca3afc09f000a1d7a11cc005013e08e2474c005013e3f1246dc09f136922f604f8005286d228604f92b890f7027c9ed4879800a027c9ab421d800a027c10e43d3813e0f4a436c09f1bb121ae04f8d3490d3027c55c4867813e49ea432c005184920f604f80051079218604f800510f52166002809f11b5215e04f902c90ab027c002917282c7001404f816290a300147ef484f800a027c8ab47e7800a027c74647d3813e001469047b7813e3fe23b6c0051cd51d76002809f1bfd1d4e00290528e8f001404f89028e5b027c00288bc858f00141634717800a33ca14bc09f052d1c3604f8e788e03001404f8ef28dff027c483460b813e3e52300c005013e38ca2e8c09f1d0d16e60028eda8b1f001404f8ebc8ae3027c0028ec08abf001404f8f348a53027c0028e448a4f001404f8f068a17001443c4501800a21aa276c0051e5d1206002809f1c390046002801088fb00144284473800a1cb2238c005109d118e0028ab48837001404f8aa08833001404f8c9486af027c002886c86ab001404f8858867b001404f8866810b001404f8084860f027c42b4265813e21a2032c09f00c9082604f886483af027c55d41b3813e2fca0d1c09f11d1053e002809f1ad9051604f8aa48277101c8394139870a4bec1c041298d463112071d29f1469034e3288c5680e31dec2cd913c80c32a1c53f86d700c1010e1158f5c807f17dc9ef401b80361a3427a8009013642ec35d883f0fce1edc5e392390b82118401f8f570eea14cc3be88170c5e29ca01fc83908c200fc40b8a2314fa2a2c1968aae8037002400d80430b8213d4694828d22d21cec2358b6922b9010e00d85c109ea0024021873300fa36ec3f387330e56335c4ad8d970e12131490d9365107e4eea021c01b013600242e086c103e22c5441f803f813e00146f2921508c220e40be8817144629cc4fa8a7d232250ec54589db114200fc7038217181a1e240698c5c807f288c53e915b1515006e27a897d0035007e39d92208037006c00485c109ea1724360801f0e6601f4115896b0e125054395849f098a1f74103921b0ea6031c8bf85dd00f6296a00fc0090b821b042e4801b09ea007c74982030e5e1ee40218129007e01c41f483ef018e074c0d080e306bd04a66cc903280e3053c01f83e907de074c0d08d08807f202418380d1007d007e00485c11bca1b042e4801b1f9201c406380ef06aa4d9492a801f01c734243a9401f9012407c00f847d08d609946cc823d00f6176c7a28c7f1c0e28b203dca151452482c6e340718b823bdc611921b06c611c43a9804304ca1ee42dc85411afd00fe07186d91519009e83f9206803f009c422401b807e024c04a80090b8213d42e486c10c02006c3dc87ef003e1cac399804300e20adc839407190124aa403880d1004f009c03d40d1905a32a44308aa7145901ee512812913b901c62308c850a01010e1f9841d202a140200fc6c10b922da402184070836118c239801e80871b041018b6906c6264407781a308d6077201fc4f500121b0458a8057007e1ccc021403f901200242e0809509ea006c3608b151bca182c06881d71552072c07985cb0b92024c682871f0fde00fc076876d00e20d8c4c8807503564ccc422407187e610745728b59202a3954511403f8412089c890803f083a211201fc48306ae211401f8075035e2084711403f80f24df455585d080371b042e484f50e5e01f45b48203040e44fc3a9841d184634644c840098036170401f8009004a140c0a281b300e20fcc8868407083610642a8807b0dd6131466d800508c2206c539894114b228dc5428e0706562bfc40385d902761b8c0578e2c80f70fcc2f9812715ca0cac09c84f506560fcc230881b14b229f403d8cc90dda0c44573828d0fb6041456041ada08229f209dc81b06ee27d41248a84827311848fa881b1d8501c628580750366051400d85c10be600fc00480250772049c36085cb06ba0d7c1158205035a01c40f58139127e135427a84f107de0064240844f10760cf43f1931c80e3080c102807700ea32ec0388451022641cc00fc01f03b901c630a88090a4e1d1c8fa813b00e213b4241413b8c2a13c425c813b15ed149e27a872f223a182a0d6c809108a118435c86bb106a180c3e981ad2385142e00d83b90d820d74113930489db404441d4481813e00146df833d06562a9c6e3842f0622411c2c7800b1c39) (ReplayFast.packedGroup 6 0xd747ec8223040602fc01b47a79152106a354c19f1c3d16ce06780d712e1156e66692068a2f298c266c6990d1e022404d860083c71f3c37f40ff999e248ca1e84b301fe231a090c8430242078c41087a115561e9c3d680eb099a38ba173c3b92859078e090841d0ab6209a024c5c303c6212467e82af220245fc23580491779078e3d08aab0f4e379c075809108d6417c74990848243210c09085c30d52210c5cd81210b6610342e181e30ca233f41578821101628fc53689d1125a145c2db87c31e32200445e831314d60b9c63d822f0e95202e87b886283c716cc20685c3107e2124774877d03c6202a2d9c5b30f420d3c439808e8b6720fc42181211736170c35485b310c62ad40ff80590e8a078c3be8901104e194487b4ab5995e28c2354ca83195e29c22c0c58107bd16ce51f8a6d140628b42db87c3132e20b4597869f0d3a10c41ab82cd100222c41ef458593a228b41ce8bfc8a2f103442485170ca228fc4e885b71fc5078e090884325ba1d145cd8059107e16cc1ce85851202078c0c28bfd26fa194481c8651164649ba0f1c8630b0a078c1e586a89203107c23c847521dd218e6578a428d5332a43e185b70d262d1c9528803176a10a41d58ac68b6718ac4318c6513a9078e315828b0d4e161413a81e30f862ad463287fb0d522ce45ab85b306ae4f640d941e38d4e290c2db8c070d262d1c40187cb176a399c43481e312ba0b2c77a84388b0b0e741458901148629dc4f785b7043201344018cf90b0924063158c65167231b44804121973601640908cb882d7075c42c4121908620fc0908c7b00c21df428b816b083e11e423a90ef24112e6e41f85c11736292c5438bc914d12e6e2e08127173632f4632883f108637dc8d5812118f532f652191a914ee315c328834e97372e6c52191a914c2315c5da819316d620b43e58cbba036142a5cdcb9b26ba31925cdc8431736060c532434f908631ec774874b167613241a78f40997320fc4218a91149629d4543892b0305325e3e19044992b039c1bf4c8f883a02ec4134c838756347a63dc7a127a21c0c26484c1167647bc7118ee905ae33f2008c805064e0ca437c801124d9309e33f8cfd0cee42b483b8c2690e719fc67e8677055a21ca62fc39b19710dfe1e1837e87630ec4987838496ff099445a480f94ce297c6ee8d39192d07260e481d102b11ed6539846119091806420814c84bf19b44a5414d8112053412f82d90c3e293c04780890c3e293c3da8e57193d097e044825f14d6210c539850514da187c52783bb12fe28fc2db814d0112097c535884314e61414536861f149e27ac49685c114ba37dc61a8f370f924d3c092860113a1049664081248e7b1f2420d461f9086097c535902f14e5178e30984f8887f02245c883c9817e00d20a6c843029a118421f414d829a27441818a6d0792178c12f8a6b108202245cd92c2877f217c20c414da586053442085f320b50536093814d14062dfc02c83bf0e7245b4047414d84be049c19a861f14da0d6450c87390b8229741e2897f00b2053411e8d508c3f170452e8c5f04be29ac5cd83c50bc7202451f8ce31a9910fe21f825f08ff3214535443f908629ca12fc8430bc6293c230873d087e2cb4501825f27de2fac4e8425f8e7a10fc596825e887f1cf442185e308c229cc420819b18f6187c4078c83087e11fa641c8410bc6066c12fc25f18f5203e2f18841033631ec1dd825e887f10fc918461f9082178c0cd8c7b0e7a210c53983af088215f45a7825f080e187a39ec80f0e7a320c09fc3bb1b42210c39f8231198a01649e1829d277a0c7c6508fa9027e3a9a641c8410112320c34e880f07761cf46d08a3f0b6e09cc4218a73125a27ac79b88f89907178c40783bb0e7a368451f884308c2315a39ec5e3108202246fb8c7b017e1cf48708231221a20b46cf85fe98f721046fb88430bc6118462b8a3e901f09cc42185e308c229cc6448a028bc721042f187310b82416a2f1cc7b101e178c307d37f011d178e420897718f6183c82d8adf108225dc63d860f20b6458c2f187f098f721040448abf10220eec235847505b246943daca6f186e4b0a296d3fd0e0614c42968bdb0f6914b638185310a5a1e8c7864c759bda023a62ec09701260af2212c1ab0849313e20c88a504a1309659d8ee8982f46fc2648090981b2cec8ca4c058d1e27425f9cb0f08312f9e03288ce97970fc41828fac978f046449d4ba9898e3ed2478c84101111e7e13288f10f3d2e9e1768868970f03a467e8825170d156e2ad808e82a7073c0a94ba5892a342a5c3c3bd22c12d6622b92b317192d06074911f011d2c9e3ee877a85cf209c1738cfc962b17c467e8fbd011d2bde07483bd0c3601547c5815695cf22ac20d4ae5811e1704133803695c303a41de823106c12b7e0478ac584b6305a560c3a51da117d62fa91cc88bf117422f46a588e21a9255dce83011d2ae611887411df518b607381ae81ff0d5c07f84628aab280c8428a2c8007000c3e190c11059000e6218ab9165e07141aa88e308361f0c6e5940b1032205c0cc82c50aaa18b40eb80030a752ae63e187fd05da301255ac7c31d2a1ff2559c7b90eea26be2ff89ae954b1ee494292689547025c1d5875b174d2a6654c8018954308541ff8ef48f9b251449a87cd127113fe27f8a76953311547d649b59512)) (q (ReplayFast.packedGroup 6 0xbce64f808e84e3282406a89d680430084179426f84de09c478a830d1bd9124e23e887e887f14f40df43c987d603bc0c043b381de407a0aac1df02a90ea65f384b48543182485d41bd88be1f948ed86c0832f17dc5a88e211821038642080e082d320c4416863d0c5e18cc0de8589087103860b482a10476065c1d483c9076602243338f65105a038476f881b1dca0fcc13983e91aaa0ebc5c882af0186125c56443b38112204c33393f91bba0ecc46a866710363b941f9827307d235541d78b9121060ad41f5826d207602921e4c08905424fcc1d4c3a9011205a40cb8359088200d21d4c3a902d21754044819706b21cc401a83af21061c7c1338b911b721804061849d138223421d4c1690baa02241508359075e0ea40cd83c9087e18040798cd322fa1e4452f43a982d2175404482a1032e08ec1ac83af0702099c408862303fe09cc8898987261e13dc851419782d2065c1d4873917310ea615085d5017e065c0b483a9047602242888831105a10a43dc849316c23e5c4c382671fb24c3c30086bd0a8e13dc98885a48a230ea44188b030c4610a45a78d3316c1065e150823b011217543338197017e20b43e193be832f05a41d481970542204c6ee8169011247a4214910b16c10ece3338813217a2f8c9df42a182d2022440985d50cce0a841d483b300d2180434983dd1a4a04fc62b90bc87bb01a41d480bf0afa016c5d187490d6248c21d9c169054202242ea83591c1e0ecc3098bab1fdd0ece4c9808885430ecc0b483dd0542400c94943dd82d2178c35f42a19026175403486010542066c9fc8e7f24810a862ea80690c020a8404443b382d20ecc69286be82d302242ea85110a3a05a430f81530bfe36e41398aa71426287c92f8e7482a7054c034416981121a4c28e866702d23e442ec80c7093e022441687b91eca4b5c07087030e161dd439f896f07760f720b4c51d0cce23443be8dc0816302c40c481688a3b147430085111a720224333881b102e0b4c52089311206286a28ec5c90baa14746dc82730a220224333823b1b8e1d0a1f3c3e700d11d0e5688a128a3b022450d85d51b7209cc6e385c90475144628e85110112175403486010d26066c63289748a23178c3a187370a3a02242ea823b0a2202fc01a8db9214613cc277882d193e1ee4393913d056a09aa3a1c51d0baa066a28ec985171202242ea89431b721804349897b066a25343a183c50a22007c4088445105a327c3dc872509de14740ba891107d514463338510930b2e2404485d5128636e4300869312f625344098667153e30a419189851fe229da4a1c97b0baa250a4c9c6930b92187a4bdc94d0baa02244bd8db904e6172411d86671b8e00f24bdd03b129a02242ea86010d2620c4214899312f634e4502499381121a4c1398dc71a72286a4bdcaa9080e03bc91e494d8e8636f20e7cb291942131488641539b72073c0a9921f15e5250e4a682728eb30fcc8704613875e21047478b4e89f30ff429442a18cba202a092c8070ec21d8c19885390a6a0a844b8411d823a049442087590c2613e4034909a8eb304944bd806910822a4c08e91ad0792250c8c943c99b721d641e4497b90822a4c4cf897b1f1220b24bdc11d1082299c549899f0bee135439b8bf710822a4c4cf882c92bf05d41f548bd9e1621421dac63d083504765248125108204740928841076a1d645fc83b5075204940348841152617247ec8a6704ce2ebc1c046419f0629621f3c7390c810ed651183b514e604946dc8273108217249da8a66876b21040928a490c560472141c24506e505362dc841a824b17042e183b510822a4c533814d0f720494511828309aa30fc0474125908204948d683e68c3b10a463a4303819216e20a6c8411526170c7b7814c824b049418183b5950a21042e09244824b22f41da89b310822a4c30e8737024a00d46b790828c3b22f41da861d10822a4c7c4895f23b2170c0748fb91bbe260c67b837d1325257e54288411526400c53390a712bd22f64fa861d14fa21045498a23117a2a144bbc249172522f64bd861d10822a4c2e1940d151617044cf808f03fe327c51b48639cba142c369461d917a210490b861d14461cc44208977029a22f453388631492047489382f713b518764bb83af10821cc4408886314922acc30e811c9567218c3988811117a2b9431149778b8601a4398886312ee28348f28fd892ef218c03488411b7209cc3988a930c82017245ec863149217044bb88bd23d621045498ab51b7249cc3988cc500b2459c40483c51b12412415c882f135e073c5594ab590c629242e08841023925de4208069023922f6398912f10c629244fa85b713b601346e1850f09aa127c7288af30f723d8a431c84110c6184c28b4863908225dc45e8a2314ce066c9cc8862917b210445e8981875e042c4bf819a917b210490b486393b603f40354517957e260222cc09b0fb61c9c39284f309de44f40a0c3050281092e101826c8477145c11d88411bee092c706845900d1092e28b824a847723c401b823a8a2f170c4208df6847708ec8d54037908237dc2e180371c1a092e4208df71b72050c1394037908237dc044824b23561e446978036847720a46fb8f27105237dc11d851703fe0eec87c4037813602248d5850523520eec01b873706ba4d741058eaf23a100de034809b0776) (ReplayFast.packedGroup 6 0x472c9018a2d221a080c2a88f6117aa29d46fb8ccb1f3a2b3431e8526885b1804538829113d60e7c4e88343071610b41f990611682293a216c3430c0229c414889eb072a28641cf89d10716204c1af931905e3031c5ba8a4e85230d0c4098291149e11841788a6b0462206c40b83f30efa070c2ef870a85e309e4148c2750c020d0c538892d0a0a28fc1488a19072e2744570852314d628b472685b70f2232147008a9b185a19ac17888688523141451f834304ea24b414889d1085a28b40488e4d1c02154413288b5063229ac5608735182e4a8c53643198b6e1e4454d8c2d05e20c62148c34307162b847dc829114d514163008a7106862bdc4e88397143202442a888a314d6140c2ea892d0a0a28b43c88c850cda380440c820907e6232c968820b1a2114161a1842d112e2742216c34307161804538839714322cb443b84411a1e29ac1058b7314d90d0e1c5860114e2280c1cd8391073a27ac4e88343140628642168a19028628b4792870f20b64f7404744f786822062216ca6d03760d1e0a18a2c8687293c409846110360d0c2ed41e18a0a29d436b860114e20fcc49684f7140645bc105892319ca0d1c4e889a5238a28641cb81e1145a1c341958357085a40fa0f0c9d10c0229c48e28a19072e4d445a4836313d63f7462c81b10f72078456d8bcc8a7f065442b434784160fcc1a382e7149d13de36b86f70dae0cea201c6a907d10dee3718470800b12a43788005100d0d1e3008a71068e28fc0048617066a0b3c1f9820b125a0e9c1b280c70bba176c25486f10ce2201c0d9830703ee22ec4328402868f1e44105892d21b220642578eb517d20fcc16792b7018e0d1c36e86db140622843a3836501960ee44e8431b9dda0dea187ca6b013629fa11ac1c50bf103662ee92b701b10546073850314b605442e48a2513ba29a407e8a0f01aa02245488cb50e1e26342be927f122e17ec0e28419161e253c2734151941e277453a80e71cfe296a0a4c43d067a230206ec3c301ba0542096c7330fb6007c71f872508b6096c47040e7898e5104399870917423ff430f85c3046a25bc65b80e7025a2c542f88ed50aee1a243ed830e825b05247fe84c728821ccc384861f046a32dc395896f0b82170c10586190c3604b418d8a2114ca276441f80fd20510c6e39984c70e123ff430f9441046a1cac0a4861b09aa170c27b412d8c32058430d84d5108a04b4577831b07e614b45478a0b160241cc51a452d8b86060c2fb85fb01fa301218dc5c3063613de6d68182863731c4505430f8efa194417281a103fe0fbc40b8a3682931ccc7fe84c728821c2430f82350e561354683896f0b82170c0478ba10efa05243ad8389023e024c18787a1107e1682187c62714ce249c539414981ce3ff426394410e661c2430f8235196e2e844d9861b162a17c476a87db1089039e7fe84c728821ccc384861f046a32dc6838ba102920c3c07392f31f7e117c18d430f8e663ff426394410e12187c11a85e51a0e015c93e8530829317947fe84c70e662e840a484f70f56015c7e941498bca031c7fe8733098e1c2430f896f0b86082c5d0877d0a5a015c0a48f5b061e14fc313c81907e60fa44b3453f82c2288c5a58a0c861f17947fe84c728821ccc384861f046a32dc6838ba10a7e0c3c313853100ae039c7df84510fdd189e5ed85ba8c3f131c661459d8ef21dd494d859d1361184e112873518a50cce7d78eb30871049640383330249184677687c1083504b60968a1f013628646bc86088c1b0b340eb412d825a186c30885cf0923182404d8a13131e2862096c4a30c4e04b44f0860d0136285c4e38a19067203dc41f8a17124e173c2818a230922234450d877d0bd1164e3be8fbf103203ac7db451f8cc2251a096c5931436026c50c8613013628642c98a1b025a284c2518a2104ea16dc28f8611138e013474c850d093e1354381870b0e96082c3ed872f047a32ca28fc2750b9e147a304c83f1445147e04d8a171432249c28f84d50fb61824397412d8946288413a89190c36131c30689c71bca285c2e7891f0672249c26880f70c26329c3858a1d04162c1c27081a304f609f418a8317025a140436946138efa1e844688a228b2720fc04d8a191a72288a248c9191446195c468862f0f36124405b44a389461ac2256c5010da9128e309861f0e72015c4f084a312fe0eec23a846b108621044fc859314464a4c50d91a523fa287a251c73913c2187c4e3891914261afc4fc92ed0eaa1cfc50d8791043220641ff84010e8612b40d9808f03e2318c25184628e871ce45f089e08e7f170450986bf0b6e187c4e387310e72278402691630fe2127c28746bf8eaa16dc30f89c707761ce44f0804d0d7e1cc49bf8f4319ad1ce63aa87430e7e1ce40708a1515be038450a83c50f511d0e2e086128e7f184c30f83c50e7e1ea42e78bd7142d1cfe1e2861316b61cfc4208843153d187e30f86131086288c35887310d7f286c3c885c311a22862358c6131082289450e8d610b82285a30fd1270c27285407087548c1305043ba44ed99961b3440b881b09da15743db4001801a00041d443ed814a0fb22f1c799209620622c4c39f1d3d095612a88a5041115f61918f848a3b018c2d48e970f2616d432a88030d9a0bc434a83190a23021445a44f796be039c58a449d91a22a12186c66b11e9))) (q (q (ReplayFast.packedGroup 6 0xa4452e8b051b5a311448b8df7088e404c14f814103c639bc5868f8517e6139a0f1c4d5147e1804538892d065e122c3dc872903c629b20a4c9eb0e9e158c52e8b09029220141b7832b0b0a29d4516822b0466111c80982f10576270c5788a6c8293158c52e8b0505220c341b3892d1cde160451682f113a236b45e68c4515a6136c7c28df902910bc620388130772148c178835e8b032c14726858110f1164e3c793588b0b0d9c3008a71065628b42038f8f06c627445e683608b031e3c1fd88188ac7158c3a783350b0a10742c09343209a3a242148a2d0aaa2d9414f8aeb14d61b042e08181131203ba2c0c5810b0b29cc3c088170b8211822c0c83f14e9158e2968a1921ba158a0f7c3a3152e2d14241811b03dd158e536852d047a2ada296ca190a370e8c7b08a75267a1d6c2149147209a20bc4188a6f192e13ec2b144fd93a22864826842909fa046c99e8a030a36180453889d1209a10a499e8a03073a310c34f9001125a09d41d59083145a16147aa8357116216043fe88010f0a140228dc60114e2310c34f9001209a27ac02e8f67087229ac1748e9505f245c400c858914da341c51f44fd88520e22207cfa5222e0ad485d434f81e6342a168c681184d01c6207883f081e0d3c0388a6d05a229ac36b84fd100e28b4195844d14310b46539840f069e111c516844d14320a443008a71081e0d3c214807114da0b441958a031a3a0dd411589eb0b82439c5e644fd881e111c1a7446796e229721a7c34f14d601c4536846714e6130e3c881e11031119e41f840f94ea01c45368e5718c90d3e0388a6d069e103c5168467140608ac2e08a5d09fa1e8426144fd94e6164c385849f098e32b451f4467907e050c539440f869e01c4011860114e237b415b8d5524c61f8c8ea83f3033e45e47df85f50992103c3858a03041608941258ef5071228621a7c071069e28b46f68d5524c6067c94d893e869f29d4038846714e606941a784c390e608ac99984c91e810d3e53a846714e601c40d2887303fe1f7c1a7446780e229b44968950855b355493181d504bf067c49f40718046097c3ed852d1a5201c410382b3055a0a3439381772176119c27e90c5240205ec28d84c30be220849c1452d8852097c23f8a190fb6180453885c10d6213542338aed02f628b43be859914e63fec23584690a5a3ee45014599907e097a233c25f0fb6008c2cc8d4f227a13f42338569040e039c39384c30a3617c2358c25f08fe28643008a71051a08f412d89eb072a37d43588a2c84bf097c214860114e229d45b8818284bf29d435f8a1904be29cc3648a2d0c0229c45e081828d973ce453a46c9856e408212fc92d0bfa28b46f68d55193e2d4c3dc83f30d3a20bc40c881b086a1e5c3cc825e8d7f342c079860114e2060c72b85f88bfb0cac148892d1b8e1a747fa88f88987031c3008a7114d6008c23f87db14321ac4516832b0d7e34a43468071040e0acc0bb872f0e4e42ec26a84fd14ba1cec4f58c5f1406130c2fe46bf885211fc50c86b1145a0cac063860114e220fc5398291211203a44e88ad303051ac63ed84471bd914ee5358a6f0db224b4539878710320fcc66583e919aa0a7c15d866b0ece0afc0d988d90a7612342fb46a983aa3aaa345ca7314d624b46f68a6f0f0e1b647f089eb04b61c9c39d8c850dee28fc336866b0b6e257223fc83f0d6228b423f84610d1627441d68d6f1e111a2e41f847f08c21ac451684570d16049c5d2808e8c3f3e7c10c81b319f221448b7447f8d6228b422b86a914061a2c150883f14e6317434686cf17da315c0ef8a6f147e1f6c30f89d117d6293c073847e8c3f432c1d68da305aa187c86183f30b36270440f46b1907e29cc1688a030d531a2c1508a5d0d1a11346238b448d1720fc53986a904c21a2c51682d1140611340998d29149e2dec53746a98d1628b441f8f6114e6050c501468b8d16115c88b87e500321aa4784838903a211d45c646a9a22e1a2c3f2801908ae34a41338fad03a21aa45a28a028d53445c13089eb0d161f9400c84571a5206c453787b9125a20fc5398781109d1a2664386c104ce0adc6cc8452846b070411a440f881e132455d467181de417a313c4530d520fc230fc3ad130d17d69948e228bcb293c99585da8bbf0c8c7fa45a1856a0abc4dd80190a8233bc47745779a860062282c4431e9d130e0748bcc885b297450c8c4513a10f4e21484471bea28b21b0c0c722450b8e220813684ab03bc8a141cf876e073a09bcb450822387c5544133874604cc4e88b410a0904ce1d18de713d60f4c51f81370416095488685f500f2422c5358e9305c6089c0638133011909563008a71052227ac1e98a3f009a04dc105827d06c237841b3914d0aa201dc176820b125a29ac11b81f10f22206457d82cb04a90d864a99324826f01343008a7105220e8c496835d10ee0d848e683f3145a031c2a888191036448c09b877d01e61b2c3648b9d1d3229d424f8831105a3ccc41e870b14d50f4e1d183d306ba47341f984c310321df4385879114d50f4e09383d283970e8c3ad848303de072c0e341338c0229c41d18291009a32cc7bd823d14de04cc07983870eb6151c3bc43d38746023c10185c102710d0e7aa835707a50a461a1860114e2204c14889eb073e0e5450c842d14d61ed4282ca6b13a224b429180e91b4a) (ReplayFast.packedGroup 6 0x4cc52781190be6078421484470882141453a8a190af60c8c1c88e2b18060dcc537824d049e2eac34f84191dce22142c78ff314d63ba43288ebb17d6041a0f0c04314e605241e5870f0036280c0f08a6f0dbe1eec5b1883f14ea310c6c890ff0d3e0be4972843883c3010c539811902921034406411980860464539416b8e321c7437084e4829b1fb410e4149829229ac36b8a2d0036389c5014149808629cc41f804314e6006c5018a2d064a07fc0a48a3f0e820f1c5868a6e8293006c51681ff04ea29d43eb8acd21fe02143e185b7116a3bc2099c04314e6170408cc83f03c5010e00d8a0300860d1a068c50b0da901c61ff87991829010e00d8a030086293c409846100e224b414a87d1100e176c37186e10b6502b63e2885880e3090440d40438036280c02180710f721f0c53a80ad064628641d587151e12445c89891590d1a03cc2fc8a5c815b006c5018291008609d40388d53125a02b440d8819069219ac44e8806815b006c50187d11aa61f1c3e2892d015a1e5c40a816a815b006c50187d104ea24b440b81e10cd629ac4348c2d1ffa28fa038c04304ea034400d8a03023202b43e88d5300e102b62da8f5880e301c4496820910d20bb49e787190dc211c42e280ac82331ff4788877d0f2228fc2f48a6a81a3006c501892d14de2adc3dd830d25d61f446a98ba68087006c50183cb125a27ac0a48243048e010c53787bb061a1e0493a940b1aa6099435a4043829208f41e589eb00862864220870f00e2034409983890b8a0462099ca5d186a04cc53a4149956e0532068ca1908821c3c3dc87c314ea445c0688133135a1ae415a86268267392c1368f0919ee0eb45ac40d18882445c5c8838908ea09b42078c5c80871804538801b14060a444968323234609244ce8aa106e60ddc5378a6b038201c40a78d5b18b21b846be884f0efa1e5c1048471015a02bc2609102807703d43f3401b803629b40218a730c02034450c814914de24b41738a2d0656130c53582f10efa04cc4038a4f08c21b84833803b0bb6176428180c7093e434c1af42f182662692173c407003629b40218a7301a228640a48a6f0266293c23082e70bb62c140638a5d06c606041058b7314d50b9e203801b14da010c539829101a228644968a4f08c2176c063836306be082c1dc83b713a227ac85b824904f609f418a8317025e12b214bc50510190976203836306be0edc11b401b808629cc0688a19066a24b412e8a4f08c2006c53a8c2b0bfa0a5440d90050f6d006e021825d08c229cc3008a710522034450c814914de006c14b823d07a634a4346842d18ae002451f429781a2010c539860114e20974527801b16ea031c52e814914de1f6c833828d0e4e13542fb85fb1b5a1a340798009077234a4310911b08de1dba00dc04304ba11840a48a6f14e61804538829101a2286400d8a3f18ae1a34694845107a6113c11e8d99003109760a4814d94de04ce038808e81a3010c53980d108fe29d40a6813304c244d428d842908cd053602180d108fe29d45399001029229bc19a892d149e11847d784ed068637dc3448a2c81a329b4068814d03c7438c53a414d81a229740218a7314da0524537844d173a04dc0798a2d1c9a38040a680710266171460b808d14d626e4831414d94e624b45278461207a0a542fd8c93190a121c1d440d1808629cc1b3814914de24b429680d114ea11345ce8a97026e046c4e88a2d23aa3934700922f0d1a42ec174825d11fe04cc23040d194da010c539892d12a22cbc5168429026d010e021887101a230bc28d40d1808620fc53a8a5d1bee42ba021c83f14ea05245378a1903c61c3c0218c8f0ca2034452e8bc1145a012414b40d1907e1804538814914de078c02180bb191e194450c8a75129228fc62b85b70d3e1a7436a814d145a03447aa832b085e1ee420d877511160a7c1ed818b032239541cb850a829b0edc45688768087052453781e3143220fc53a841d0c0229c449689eb072a010c53582e70f5a274417886c1091628b47aa832b159a3954800880701ea0532245c41d1aaa0adc221850522fe0dbe4ad8d9885e329745e68ed885cf1804538814914de078c50c89eb072a20fc53a865105ce19fc0248821145a31fc365823d1baa1cba173c60114e20524537841d107e28640f1804314d627ac1ca870f14ea0cd452782970d8217642ed84af018e28fc61190e509ea43d474989a11b3215542828a2c80871c3c77480430ca2108c3608297949e29d452e8df70bb634046228c57118a1b3a0f1ca19107e29d40a48a6f083a1804538892d14da1f0c0f189eb072a092487d8a6b25b63ba462c8d5b0e3a10d43288423091e1c4c5278c650bb60a5c0f9c0af08e5078e41f8a7514da1f0c0f18a6b165a03420f1cf2d018e0edc0a48a6f107e29d453687c3083a1b5c068804910ee082c37b877d11e6344a0a4c56314ba1d3c19a892d029229ac1788a730522235460d8f7b0b260c34230866d07e6082c1738857238a2f3450c832b1cde0ddc0f981e28293052450c836f14ea3d8411e847f156e29b21b7c563186e29720a4c14914e60bc62b18a5d107e30dc53a41498ac629744968291061a05245968a2d065639bc58481e3865616020a4c291061a158c52e892d16120524516832b1cde16020a4c56306ce18045388149147e00245e689d113d6)) (q (ReplayFast.packedGroup 6 0x10d421b875283a7210c08e80e107b6048c6dc840718f248f474983ef07d204ec077819d02fe074c06f43db9086023c2e0811d006e210464f808887a720946af8cfc868f45142824137826e170c1a343c79f5a387c039819f288d0ed6421811c8753327c7b24347875e2e448418441026e023c0b4c2071a8a0fc48bc840b127d04de421811d01c236e409b8841011234ec00d8367079611840b441379082210c6dc844120060d1c09b9258868f0ebc08e80e106323684131434389361c8406183888677210c08e80e102450c6639b8c3c862320fc17d86930036266c72b8db8861b09cc51a42fb81122a42178c5390a6a25c2173c20b1e810b8610c8fe118be0d240ca86c485b30e145b4893a855b0bec3af429198021bfa126c25103f6003c5ff42479f62478c3744177874e3ec48f191b082932df4195831100161202069ca9708be045435c84b880a350f42594043904e0fa41578cfc8037006c501804314da034c5398149028628b40bb8a6f00a229d4223883b0f721e0460389a5147e039c5358f170db20cea028c82900a1090e10c932e82ef010c53681490036280c0698a73028628b40ed805181a629cc736804314da01446fb8a750d3e034c539801b1406180453887d12002354c0a18a2d125a075c20d87cb1b1a3a544178a1905f206ec80189eb13a23cdc30f85890d8e29ac51f80e70bc901460698a730036280c3008a710522010c53687d11aa629d40a18a2d125a20b431e817716a6406c7d78a191e921b4c5da8461037608243fb8a3f13d6217c45280e71cbe29ac30f805082ef034c5398a750c7a006c50187d11aa624b40bb850103ae19ac36641db888e34a20bbca7520020ed20a4c60101a629cc0218a6d0036280c538892d0d1a052404981b103aa076c0bb824314ea11fc35d8a1914ba050c516824713d62a8412692630fb645ac13584d5196e340c51f8e5d176a16c44b4424d81a629cc3008a710036280c0218a6d048629d423f8a190292091c4f58aa103621a344968a6f0f020c34665884f03ae1f043df841a848f090c53a804314da034c53981490d7605dc39a824714de1e044d280e715bd091e0218a6d02ee090c00d8a0301a629cc0a48a750d76050c5168a5d08fe076c0ea80930d1a498c3ed8aad22d5090e41486bd01a605dc0a481b10d1a29cc0218a6d0036280c4968d530fa220b431e90010f72106c03e81d70b6228fa0bbc01b1406034c5398143145a29ac0a4879110320fcc6c241498d1a05241218a750d8615ec0bb8a6b008629b430080d314e629c400d8a03125a20c441682fd02863e7c63e8d53145a075c20d8b53143206ec80189eb0c3e27420bbc2430d86168c0218a6d0af6025c0698a750d1a29cc148892d218605dc9e48a3f047a1cd45da8c57106220b44f58193036e19ac17e85e31295090e0218a6d02921ae430141498d1a034c539804314da006c501892d14ba1af462e91b5057a11fc2bd859f0b36050c5168447048629ac34581491f3e1e4413a8df10a76007c57c8a3f0aa22dfc18c42438b3e034c539804314da45ac0bb82ad1a8a4b645374149808629b44f5844708fe034c539801b140629ac34591fd04d60a3453741198852432a069c0d306ce046452e883f14ea052400d8a0304860c945b8863d20aa2dac21c424381a6046452e883f14ea05246218a6f04861034220890b07d235542d08c690c0229c40218a6d01a6052441f8a750232297400d8a03048606ec4f58c4314de110420683e9056a242c496877d0f422aac535816d18be3f8400c8f0b0af616e431e90550835090e0218a6d00360b644168b7104c21ee4214872f191600c2069ca190036280c3008a7107220c8c0a4883f14ea224408c8a5d1a02371c516840d102624b46218a6f048617540698a6b048e1944413937d0efa061412685010da61fec3e48c450a150936031821b0ce60d3437b88bd11c9091e1c883231122340462b890f0d9e16d42d7841b06ae232412385010d8a086c6884247a466063c1a540d38292010c53680e71dd2034c51f42438292006c5018043107e29d46218a6f023229746808dc7145a10344968a4f188a3b9c0c68a6b1dd2194462b857e843b14044b486d2823320fc53a8149043a28646e38a2d0232310c537421d803620fc0a48a75043a07fc5168441081a310c4068a6e843b010c53683ab0aca23ac51f821d14d5052641f8df70292006c501860114e20e2c1c8839b073a28644f58b0b13a108760218a6d03c229bc9a193c483c724cc0c54149907e395c00d804314da20fc6fb8a75149e052453781e3043a29ac1218a1905c207fc51690030d824d0c13384fc8487293c00d8a030d3a1a7c49683231fea106c12186e70dca3b9c2c78473019e3c3c167834a8487006c9728a02843b293c00d8a030db208749728a18843b006c501804314da24b436c821d13d606ec7138a2c843b1b6410c86f91e1e3e6c3f58ee711d1078e53a8429268620ba0a4c149107e37da0a4c04314da006c501883f14ea078c0a48a19145a078402e41e38036280c0218a6d14ea0464516805d154e31fc4d087b9047a135427a8e3f147e2f7453541e184c236643ad90ca829337e42068119143204ce220880c823310340218a6d0c0229c400d8a0306460e4440684290a0a364c6cc40438c0229c400d8a03125a010c5398149081a) (ReplayFast.packedGroup 6 0xf1601a8e9c877700d438d43b5806a14821d7c03525390e3601a922c86b300d490c408b806a022a18cc0350c410c2601a89f2860b00d449e42e3806a1892160c03515110ac601a8a20854f00d44224279806a2a3a139c035148d08ee01a8a64840f00d452b4205806a282a0eac03513b1074e01a874a83a300d454141ad806a1d120cfc03514f5067601a874c8337046c5e241698cae283208ec4b7017d038623e8886817f249c53340a7950a06b4511409b8db61b7443c401788ae026c00b8093014e0e2495f830507d2067c1f840a7802e025c22b809b0c4e0ac436080170136025c22b86270612317488b40178136115c00b80bf02d23c245b6809b08ae005c05f81691e120474070829f040a074470f91ed00ea067483d9235014e445c1d68494814f029c3dc883919d21d8c4f88a791fc2282205fcfad0336100a00bd13108ae0e2411e80a70136006c00b826d040e074c1f881d5222e1ee46748719000e2a1200bc4570706342c7d686c1011e031424b8017057602fa00bc03508ae342c1c18389014e026c03b807302fe1aa488b871f0476444c230862500ae3f4c46a8016847701cc1d3907f1ab9029e22b80a7071209cc6a28fa5171a0c146b5833b0e16125c062419f833e08ea139c0a708ae11d41c1425f8136206c6b28f5e83d3125c385419b9f5a0aec0398e1e823b45e40e940a78136029c08e811505c6170404d8d4917da484a08ec0a7013604745318d4717d90476079809b0672006a053c4570136029c08e911703d2074c158820721760e240cd8f0883d3115c0f483891796115c0f483890706097c18280be84d7026c00d84610c65097e22b81e9070602fc053809b057601cc11dc17f018907a622b809b078e03cc08e91170d1a115c04d80970c4e0a9c0f492ff0182172c2fc8a6683d3026c22b80970c4e0c1467b411d814e115c08e81e904763eb418483f08477026c70f8073033e33fc7d241e98f72115c1c4823d13621f9495e411d814e115c04d81d3040e04741c441d387d2097c1f8411d8136115c0b48f09014e04740cdc3ad023d047604d801b022a276c1718a0d1cfe3a82070c09b08ae05a41d58f08814f115c04d80950126029c0e88a9907d605a467b40a788ae0e240539117211a075486740a788ae0e2411e8a8b0f72029c1f28d0b16c62a12053c45707060e24049802303d21c7c05387031ad602fe23a83e8814f026c24f84c114b211842ec40898eea16843b9407b888e0d9c88b8b6f135a348a034c33914cd00de30d8ba8806b20241c68035094600dc03d819a806b02fc0348035014e4c0201ac069050e02240708a61006a210c08e81538cae329203dc0690b8201ea044c069006e09cc0448f6d11e103862e08068811302fc1dd8035006e09cc26f884101122dc4214842f0946337c1c1407b84760ed2034c84300d2202408e80e114a21e4403d82fb027f026c468801a80f70474070807b149a00d4281806914a21e44492803704e630d43e4813f07ce279c9a7881918fa13e45b8413f823a01a4070827914a101ee08e806901c229443c888cc80d3074c05f80371086047407088410112054c69e813f0e6201a41ee807a82a7210c08e80e11082022401a850325ea293426c801b02a61c8a0e9c26b10120e341da8829006a140c84a80690b9202fc1dd80350a0600dc139823b0c46371c4188b31169e0b0425140bf908610b42e080bf07fe21041ac88430112128c08e823b006e066e6e38272817f2ba413580bf06320ed205fc809071a210c2e0811d0036195c01b8273017e35849d640bf806e09cc0a18a06806b00d405f826b147502fe4208035011202fc0e984a3033600dc13983c51086368408e823b1b8d074e04483af1302210c6d08069023a006c0708a4d214e294a05fc03503a60f6c39b844f173202fa227c843085b04740708319806e09cc0a189fe83a700d40e984a31086047401a80e1149a022401b8bc104e5074e18c81d307b7210c1ed431990860c641edc11d01c2098a01ac3db085a17044208089006e113c4bf83c5077600d2227c8410c32210c28b8ddc885b0f6c2e08a3c87ff00dc7e5827287b70f6c1d783ff0c3225cc4bf8843108202242e1801b023a30d43e18d3914ed0ffe1ed83ff108202241ac83ff085a0f6c2f9803704e6017498189fc885b00dc1398841014e07fa1ffc8411486358404443db899a00dc13984a31082371c044438d90820bea09bc09b0035029e6409314806f210c08e8037026e029c11d88411eca022219dc20523e50a8e3d382a2826f170419d826b0b82029c01b81370946295452991a313cd0a1e2e1801a814f029c01b8841011217fc9538dfd1059029e053826b81c20ed2053c137014e210404481d3147600dc52a8e410769074e39b912f255d029e526803714aa210461b8088806f00dc42080890f86210c08e80e107b636e46ab40379086047407083db024636e409b8a531082022490580370e62428c63387311962361c0a08d4f0ef500de1ed8db91086047407088410112482c64f884107b6210c08e80e114a6294409b8123014e024c13586c1149a00dc6dc89e70946074c4ff838d064641c400d846101120d241ff842d0e6e1c9c3dc8f6e814f1b04421811d01c20f6c0538a3b1b72118401b8c56814f0f6c6dc8737014e0ad400a82871ead10b64928a3b1062))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9e2bd8496847f104c1af835d01de0cea009c23f033e108c0098327061a038c22e8279040e199c1928205075a4f0222ec0e3061a0c94102820707a336dc43880c70456381c1f34327884608fc0cf877d064e0ac419182051f1e101c1dc898926920f4403a85b1104e024c22e833a864f108c160900307ba0c9c09b8c4305f50c9e2d8883f05e30bec4d78ca88027108c11f819f05820c143be8013050e144c291820506460c9c19482b120060f742ab882704f21e3c32b82f08aaf08fc0cf84230a2610342d84513861a038c19283ad16820812009c423047e067c3be85130b02004c29182050aae0c8c1584013861a038c00983250409144e11f819f0efa144c18683250afe0812289c65108460b041828523040a0c8c19383290562400c1ee8513121609e43c782f08a27108c291820506460ac480183dd0ca231ba211c23f033e144c1588323040a16cc2e484230b61172628982b106460814071877d1a2616c22e1c5c1047516ce28982b106460814071877d0b86344c11f819f0646081420381d50b9206042d945c9840e35a413c45c383aa144c158823f033e038c1918205080e170c41f82fb135e17247b7823b272606022e4c57b07ce4d9486445c38b0a14d42d9c23b07ba3112289c5130b630d0c13c457f8bce2aea2abc4410b0215fc8758fab00f20fa416b82ab0c0a006a178c55705e218ba2abcd4b04f1144e11f819f0efa144c1868325040a0e8c20e88270ca2108c9ca82068a2720fc17d89af1952103441385551215125e2a58078892b05fc2c480de86770fbc998833a8127024c19d907288bb05fc2a5439987320752159c669203908fe375823e8543011409682b305410b7e06584b6856720fc22e91290126025c3be88390fc64a040198f60854304b441f8839217648bc5ce811b23a909a6531878114cd08fe160877f033d011641f804481870ce44e74045889a01141508f8d198244dc00c4045825a0acc99e826704d21df409b8839011e011441a85570b0a2e74061823f092a144c0f485951efa0b7a022d33d04ce20ec3f2871f13623f4424b80451739139e27389da86871e0416042b38efa04b43ed87750b6230ec22e89a905660d0a2d8c77d0fb605ec2abd22f173a42ec69143e18d1a05a2177c94900aa2ac450042eb89ca234c46b8473279e0d520b4c65d21a10596381870b0e8225ba096c83f141a04dc468879702d2206c16982ef0be60bac4fc8915037204b434a855707c2075c0b2896911a6106c0b086d50fe616dc4fe8949140e093c0b543e1907e283409b816910360fcc92d83e105dd155e41f8a0d040a04dc0b4881b07e6496c17782eb13f20e5c0b283e19c9a27ec122c4471019059609b812d0d2a20fc0b481b9141a23443cb881b05a6496c1f08a0505d627e448a87b703ae215420d8df5047a093c1228a0713be1f6c71f412d826e20fc0b4820503722834468879710360b4c3be925b07c2281417782eb13f224544c78ccb0d9e27f43db81d7036621540b2835712d20ba41cb90bb1bea093c1228a0713be04b46944165826e06c40b291d50c690bae17782eb140a0f8609b883f1a722832177c915026e2804706883f141a05a43178927199623446bc881b037212342ab87b70a7a236438642eb85d627f46688a07026e20fc506816910360bbc0ca8f911c790bbe41f8a0d026e05a492d881b11a20b4c48a82ef022a046c4e291d5245e1a3485d82e911fd0bbe48a883f141a04dc468879702d2206c16981b31a2a075c2f982eb089a06e4056902b02d50bae2268915026e16dc41f8a0d02d21b54468898f1036496c0dc81df05a61e5c34686951c1a06443838d29107644ac0d987b70032281c3dc835702363c4417682ef03ba0bac38c815d100a0f8204fc611013d16be19a839d08c2050c4ed45ab8d32176c5b590550c7a174420d45a384ce26f2185cbd506162a5a0cbc68f032d168618b89288b3f008c3604599900a3eea16ac44105a90226630808880071e04001407380e650022c9c62b0d091626315893e82ff18ac0bf45858c561a0a2a6c62b0a9903c631586bc803703c400d45818cea006a2bfc679003515ee33e801a8acb191400d417382e6006a0bcc1790035158e326801a8aab190c00d454f8cee006a2a5c67b00351526359801a8a8b152400d453b8a96006a29cc545003514d62e4801a8a5b04dc153409b900a026a0cbc653032d149e01589648a432c4c433451b8722177a141c4350505145e23a891085ab0eb416a44fd8cba39ea023c73b008d13e6315864089db0f2c96b44e78cb609e226fc5cd04f11366620823a899b01dc60644c3805616ca25cc0e71751121e2438cdc81f72c8407d422d8e8208b225bc02f11d112ce01688a08893112462a4247874e091a256c61b1929128e2e08ade89371cec64141c78746071a247c5671709122e3a093e28903194c568447f856e168223ecb4d060911be3d293c687830f0404744678a9e08ea230cd310619117e96a827288af3aa40cf4451a562081a227d0df061910b690282fa821b0434184440398ae2ed4336866b0fa218f480d852687ff193c00d43f18b6e079c449889510be013c2d5850f0a1650f43e3860c87cf3f6400d43e587020e8c1d581fe806b00d44da4161806a05821eec0351321038e01a80e287b700d44b643c7806a375a030c03500c1) (ReplayFast.packedGroup 6 0x4b41c88041827e09e2001c77d000205842168003040a0e3c0ea804104e61d0415387a1006a26bc2ab8055012e2524278861502be14bc18985a70ffd010602087a1054d01060018001040a0e3c216838b135e0a9c2db81d516be07b441787ab0efa010418987fe80071df400083910006117c15387a11dba301a001c00300020e4465a877d02c212b422881570f4230ac5064157996a000c0b081ed00020e44216877d006a4eec210815706263f6c5038949186e2802001c001072232d4216877d02c22d7c7df8a0d006a3b740018a070e6a301c22f8055091608b47e0807887e3206414a87fd1b1a0b2c43443bf99560f9a087c73509450106214842f090643ac186400180820004087842c84b714d42e740018562000422f89f90b6e0e7448c8137107e288c32b898f1aa61f4446886d50d2a1e5c4b4410f8002043c0b0882f10621ee43e18a1d0e6a096c23386a3158a0f9a12dce3f04b61b02020c10f077e000422f82b113f20e7448c816104ea16dc0208c57176a064c0db81e707e220fc44a8a1d085a217c39a8c43009e00d428787a12149010615e8040877f000422f82b113f20e7448c816104ea288c2db81431aa61f441df81c5057a289421d8137117e23443cb81d6877f24644c784031c150896112870a839302241f5410f85620724216810f0002117c22b89f9073a24640b0827507160efc1bfc42906fd0efe158800108be27e42db81c9085a115c1ce816104ea2df441885cf0d3e170422884af0a1e20bc02787cb077d0dfe2db82bd18ae2ed40ef8193036e120c189880310021e543c987cb04390af634f869d105620041668e950a220f7a0e4c609026e34e422b410f821e0fcc000845f0562115c4fc839d02c209d40d6870f0b6e07242068c1f14220af42f9883f085a40045668f5506ae106442d8b0f009e143c2868ec509d10af65088c1f0562000422f89f9073a119c2e78bb51cba07745128137124e0ce44408aaf09aa18e401a853305b507768008acd1eaa142a087c3f308ae043c0e4840d183e345c50e410f821e115c000845f009605842db850f095e128c50a41c99a5a288a087c51702c100061588cb502c20e2c02a82bd0392287439d8001021e11dc4844001856232d40b081c9143a25242e7873b057a000421689f9073a122c0738451039a31dc41686cf1dce1f2c3e48cba839b10840a341c9857a0ac465a8001085a058402a89f90f860ffc22b87410972114465481c908ce4b9c3b68a11081a288a0e4ccb502c201541c58615039202ac0d4837e8393044c0f581cd039215240ee44b98c36170425c43ff8e1e1bac36b8a9f081a4ad215ec00102c20af44a48a1d085a0c766578534815732d430a816100aa0e2c3a0822d1efe02ac26a8019063a2d0c14d42bd856232d42e78467057a07b40f581df000210b40b08055071630dc36786d3006a19442d38c65143a1cec824801909e64df4297861b18ed0af6000842d021e28743e18937057a0ac465a816100aa0e2c30a8d9d02b61704010cc1d0041043e0b08949021e1354337410f856232d40b089490e7601541c5810f0c36428404a9228821f00041588cb502c2252421684670e7601541c58451021e0ffc76c42bd856232d4000842d02c201541c584ad08a20af439d894908ce19bc0878ed909aa0ffe29580f3093e304c56c42bd800210b450e8e050f8614d449b41d98a8a1dca0abc38b02c232d402a87411c5210b40af82a712921e84233800f986e00d2000c2b1196a04dc41f8a230cae055c0f681610a0624644fc8c8508ae122c7fe807908a2154432b8c8500e2436c2ec80650002233c0a184b50bb6003c2934157907e04dc0ab81611446195c0ec8ffd190a115a0ecc1371446195c06385db08a1055e0b0838b1b16186c30a845108ce173c32982b1196a11440b0838b02ae176c2fc85f70d9e031c0798e7103be2b6422f41578bb2114206cccb502c2049c228815508be310c01a87c31dda1f2c06c81b1160a007c50e40d98bee17e411c84190722040443e8b0f251203620aacfd50d3216dc72e8bb5172a2dac2fc81b512d24a44285410f82c232d41c585a70b22055404a81eb0b7616f403a856f00aa055c0ec810e82af32d42f982bd01e645dc19c83fe82ab16442d38451196a0e2c2f9860302ae1654292831908be16fc2b78c11026e0ffc2168b3d0d3205545da452582ae16542d385910c06058465a8055057b11441c58c11026e10b434c890f0da619440ef939107fd055e22885a70b22180c0b08cb5071617cc2dd85bd00320af403b856f00aa0c742b690ef0a4a055c59e8c1107fd15b62de85bb0ada4f9c69581608c0717cc07986030722173c2fc46038be603cc70685f881bb015425e80dd045918067b7863d20aa41d47768bf28ab31a3c2ac4315862a03ea2ffc335073604322fec5f5073a27746b089d4870711a41c145f584760e744e740378e82039c02a80368bcf288c00b8a368bcb082c1f983488bc733b436045df993621922e6c24b0e15172613080308b6705fc05e417982f20faa2d8c38f03a915fe41f82fa8027004c17d8343107e09e208dccd7282a046c0e34557986e08ea009c2c1002615fc2ab85818d2614d22bfc3dd0aaf201c3a8882c8a2712f40a380dd83da0372260c261202d125e14f901285470bd4151445d89821c0a211c73510dd)) (q (ReplayFast.packedGroup 6 0xe4c0ea401581122aa2007c40703b2005428281790031000600080d9001e0bec020813704f2114432e82051ab23e42020c04102c23ff406c800f05f604dc00080aa806b30d411d400f800220a4153400398ca0742000c00302262cec41380d9001e20fc216854f0d26194400085c104762d9c01a8dc708520c3463783d2801f20fc216822508ae044c06c8161001e000c020805500020814191838b02be15ec03c831f008e25240b784cd04421b02023c161022615ec03c831f1052089459d800f0006010402a80d907160f7401a934b008e0f1c0b781aba28a108200dc01b07dd011e02a873b209207648548019008e32fa0afc5931a2e07b40d581d115b225240af422582262cec06c8161001e000c020838b091601e40f688270af606ac6c58ad90c2a057e0798339047500d662180348227044c03a80d902c2003c0018041071608940af83dc844b03640898003107e21241e3415f8b82057c23d882682df31249b9415f8c2a015428c815e822720fc21680d902c2000c0208001040a0c8c2a5856f0ae6044c0e88d171a56067a089c0d90d26003c0b080550e7625242958aad0475010606c816f040e0a1c089842d01b20104001822510920c347f48000844b03640b7820704e616dc089842d0ca21704487823a82df044c21680d902de0104139800302c248ec112857b0a9601e42018035135e4f14211819e88430abc6c785050aca4a3a201c0d904e648ec0b0854b167615ec03c800307ff0c7c9a583e6844b05bc020800302c208942ea8113085a03640b7827302c200d44d793c5033e0efe39a83be844b175442481d90b7a209c59d841f0a7215e46f4848f22ce133a0b7c113085a010406c8273000607440b7830d109216dc3e1816104ea194462b82bd105d079e44a81e682eb19a43328405060e22ea0b7c0d903a23a04000413f8cca2cfc2f04113907e010615380d904f2044c22b87910081044e15383ff01b209e41398003001e058409f81d1022633d401a4113880605bc223813704f209cc32b8ca5047642ec41d912b23aa16f40f58113106e05b403c84210876150c1128174887704dc2bc85c10b0910862b384bf20fa05d2201c2b50fc61dd209fc2a707fe111c06c800302c241a439a813f00261f6c0bd8d292176366a09fc13f054d0ffe06c838f84f20e3c10242c79b1a20b4163882e87e302d431b416f863e1024157816e87bf1f2c39e43db9b1a2d4c39e882c86d736345a9882d0f92142a0ecc7dd03b10bbe3b9853900f103660008391025a283c1778edf07b60bbc06c816100020e440968a0f0006003c1ef845f0f961f241b543df825a283c02a84ad0c3625245008bc113f61ee476e87750ee60abc2c880790ace14c21edc2ef01b200041c88161025a283c0078edf0f961f2439d845f06d7049c2db85c114023834680886285df00041c8812d141e036461a818281b300041c8845102c204b4507800305de0dac3dc8edd1dbe1dcc06c89490e4a487c26a87030ee10dae0008391025a283c06c8369995214d21a2c54b10910bbe22880d90be600040b08391025a283c6c6800f024e09d48008b530832021442f8b0f116a013c1778a071dbe20bc79d836902d50bbe0b087350e76115c618845e81b300041c8812d141e28047068ed901b20dac419414b96d6340420d40678dea1bec36e82cf0965000e001800f800232d42d882048007003c0a5800300ce09cc10284570efa170422883bb02af0d147574103820604041ed414b801e055c2168001047636345b58d01001e055c216816104ea00040018457040a019c11d814b0efa0d5c45882ef06821bdc401821b07bd0d0609383c515560614285831187ba1b4a177c00f00ce16dc139414b8efa09e40a584f70efa1bec14383ba82af003c0ab422d826e20fc0d4c8d104f1019e033883f001e000c03381370157115c69c827880cf003c10280030002019c1e292e480cf0584000800308ae003c21680ab040a2aac03384ad08a206a42818323060a1a4c3298d1703a2252411d8ebb0bb2154c40341a9804214d41868bc1047502ae13c8503040a0c143be8f9f103230ac63e8d5300ca0d044678d10801f000c0008161072204b4507800f01564fe44a48a011c1a20c41b585f8815702ac01a8001072204b45078e39188502ae007816100020e445558067095a114405581a9004227ea0d4c161025a283c0008aa717823b7c4a48466815704b45078caf140e1cec177402182e6407c1f3400f8716058413a8001072224540018127025a283c22b845f001e1df46038edd00ce0dfc2db8b7116a620c423389550b82216c228804f0b8d003e22f8001072224540b0812d141e000c22b877d04ea28342db8c0710061f2c642866d0cd621a41658818800708b400187a100020e4409682a68007000c000822d072204b476e400382c2000c2288f631ffa117a001c001045a0e4448a8161025a283c3be827500063efc3d0818507e22832001c1611ec6117c3a08001045a0e440b085d5196a000c1c5800f08ce00844a481eb03da02ac503400f845a00041c8812d001e283a010c61500aa057c188815b003200840d48e28845b055c11682a6871f050c186422d82ae10b43d08035000226bc11643118226057a116ce89105a0c44186415f8c2a36720abc83f04f242d409b40038efa000c41f813f8002) (ReplayFast.packedGroup 6 0xbbc8d484ec85df0edc20e8c8f0af64a2c17744138a6a06b605d84cf03e206b43288c8f0d264b5a0d6c1ad0d26371c61c41ad945e28a42408a268177133c1db81f100b2104c5de80ef155210a423681ad01762d1c00741ad835a4e2414d44cf83e209d423e82fd03561a0c2bc84cf0ca216f49738f5520023ebc3f98357121e1b5452f89cf03ca1b122ded2d3241d133e13a81f100b20bf40d586830af21df426781ad0b791a1697391e709d916f648088268af31a1434587c31d0250e2267c1f10d060bf40d582750e1e1a2c3be81d90b7a209c59d841f0a7215e48d384ce8d17307c00086850d1246ac96990c11eaa31fc82384190f664142344cdc7241d1a1650a8a1b13f2271c8218a128d0707c417e8534835706ac33fc40d00424df20d5c57b0a962aac03c82af03550bf617e812323fe2d1a17ed279247627f20f8c28705fa07c46548b47105619fc96b41f185fa07c42818c1f0b821462340c69325d114666548b470f8620ac3428a1b142e180436d880685fb103477c81f10d060a1c1e585030b8232a45a38619052214641918a1683e307c434085c105f912fe2dc86f485fb1a0c1438ca9168e11dc17e882b0d0a286c4fc89c71426285c25f83388d0b371c23a4683850e18766548b470f721872340c1f1024219fe20e83b7191e4a2c67e41f18b8218a4143808f1cae060c2fc86ab195207c43ab863d01f63e82086d1b30219191e3238a508cfb107487041678656059c07a914e87af0f5c2ee467b940e27e41e68edf0e3234fc5974679895e3ad41ebc959019e2142161c7bd193a2b2c9a0904d18862bac55781f505ea0b0c1eb88de8c9b204c0678f0f06960b3c202464794aa27fc09191848baf1b647138f67147206ec4fb42a38efe0a8a04dc6470c123a2c19188071f361b6c04d821b0f2a0d241a68f0f0df60fd42eb84710c9a223446e86a1087d19de0808cd28b5b19dc2d692e90d46298a2d6c7bd1d1216b233bca390ceb2844515925319a519ce5298b0d14a919c6371866f88e6041a334c323032e201a333c1070afb1a5447e86ce820f220c20d81070af91996304833e86f72bfc1bd88068c87194c0dc85d90d1e249c6528fc30c861f6232fcc730ebd104e209901f044619c227dc7250e4e13ec0a0913e87271a441c9465b874a4f52327c7db02f61bf43ba8141051a32dc90f90b91ed10f8e6f183e28c9b3aec2ec84a91f3625f40584645956229a2321c665103919062a588268c6f0c9c413463584560f9a19fc7eb0db23e6c4038329096e177419f918a8c571b643c5862a8163176c05886328c57085c37b44f787ae201a20bce1705de105c27b46078d82099c61f85df0e4e181c896819c8c4f2e4c36b836d8d3e1a74417880706da0be4192843886d71e843ba877312de487c7a0402d9cfe0dac367402b805e00ac0169093122911f623e89148c4b3d2c56a4623959636d49a046219c9e282230fcee70b1d186676e8e0d1059094625584a104a118363048e8b0fd606ca304c65f1ddd180e518805d140d17be3998c3c8bbf13d439745c789ea4bba128c5df036507f60fe825089871b6c26142a39f361fac15145bf900e4d4c57e41f38eae17e475a8cc903e50bbe55582ee8b770dcc4038d95229609d40ce45b1856e257a2cac5b9100d164632f901c8b0b1ee4977457396be208c27b42a3988641343de90c1038a0a8a2b7ca13143e109c50a456d8eca478204cca55013229322b2c5c10ac9159e8fc8a308acb1f6c3ba817b08063da439a828d1ade05022a9d179071115263d0854398c2023a298c735158914ae0478137124e0ce426a80f3257e099c2f745258cb23f8a28cc63b100d1446418842900850a4617e882b165608d45b58419161e144483a870f0e2246dc3e68f9b05211446006848d0eb913de0b983ea89e306541a444bf8eae3e6c07d44b9940a28249c08dc887530a1c047818309720ec45b386a319a610a41a783a887630ec454644b9941e026450444a3a28a1532151c2a315d5123e285896918e60b3223bc6a7149629a426d86a10bed11d64e482f71455119e2a6877a88bf382459344578c661146347869314d110ee5208a5f125629da201c17b0fb6366a1ecc5c1011e225c1e9c259027101061b38001083a010441343b194fe0cd41d88117155d0ec653f86d90efe3f844fb8061155e06ec93b421384ce04e20c4c18924d2421a0c4c3d312721df42168a790f2a0624328854f07620f642018a328313057c3c9879512721df4413884907e628cc6709001064a100c2af82130a5222a40c48b32885b326421184c919fa473a201c32506960fdc3628acd1eaa40041ab43d987a624e43be8849037619442a78cfd143e1a4c15f8423064629e43c9834b105a1fcc36883db0322075a1e9c3350efa017497089f1109219442a78cfd0d4e1a4c15f8c57105a057c7b2863d148a1fcc07386d114f206dc1d88219169610e21d8c6930f261a9c41687cb0fe6057c368818f036e4fc21a8c70b04160d421c9c695083508961ec863281170a1c1c1867f00ea0894160937d155620fc2348475081a0bec1ac830d01163fa4158408b84ea1c3c03b808b184245941d84383883a3692112c5c104430f740bccc430afd05be1d6838282bf2d1c1434113a09a298a06cc73309ea335a055d0b10119011e29c877880830e2c3d78fb90612))) (q (q (ReplayFast.packedGroup 6 0x28a2148c693168e371c05891fe82e3018c00e81270b82057c1438001200200ac60f86930c7a31940b88a11142e2b345958419100e380c5878f4b031b142c5da41718d260f6c217818d1455018e0b880630a2a32a425c882c844b16dc15e406382e20074093822500c600241dc8f8f0a462ef410580c7040332745228eb514a9018e1e5800100c6191c100829105f9080631080b10cca287a031c00100560f2c2ea8201050e000431086a71ece018c50f422582e200741e1822500123e3c2918bbd0416048c0638c9d1d6a2912112c171079600740008225143e0a8c4fc422587961034112828702460a4601590011b1a2d4c1ab8355083622e447183df0c462822112c02b078609d4093862110ea1a4c6548b4718860dfc52289490522298a0b8c01d044a0b840b88a1b044a27b41ca8931079600740939427140a0d1c1298021080a294453b863f0f864b6c6ad82490dc2239c21a843709ba3b9c3378357117219321a3c3cb0c3a02c4528422582e2286c0d583cb0c3a02c40914171803a05c411282e1000108960b883cb003a0b8411289f9068e00842028a1d09a31f0c3138c64868f1a9c3498b470c7a10e40e08339142e170450a865306650b867398f8f15563a4c1a39012844b00740b883cb024e0b841298021080a0892242c68313bd089601590011b1a2d4c1128357083619ec45c83de880b2aac42481d90a96108403c4021881a00821efc3231dce201c32685b8844b00ac11242e180560f2c09386a701621874112c9e713fe018e6c6881306463f1c10c8c5f06ae3bd40ca88b9080a0b2c36280630502200c74885070a4105c620681ab02e200040248497024505c60d5801d078609d420683cb024e1a9c0b889191c0a1a4c5a3863d06fe10e450981c112920ce450b417183560f2c00e80b102460124015817081631a4c0584171878609d4206812704a6057c2e0869306fe14446328c9f1556208425681ed0c5a05c451e84850c01063633b8594807f14d4531401d831a007450d8a2f085e371c5a384b8803b063400e89191422271c7aa8acd20020d5c20c841b161e0b8450a82250b9e00fc50b920d18ca07cc83a86c50c4908968008acd1eaa10644e389190b0220c429a86531c0e332411285d901963b1423842e1803a06345089001159a3d5420d8357138e24642e085cf142e03ec14340b981ee02e207dc4d106721b1466480f701f63f0c25f401d803a37940c682e1242a0c0c2de92e71caa0cac2178bc1159a05241ef80f50b290c0e2c092ab1b8e14d4058c65316a60f6c44580b085c306340af842f139217049698c4514550636170818d0606286c1f78a1e860706341818a7918861a4c25cc53523550c0e170818d081a0c0c1f78a5513ae125c29a8bb114c5125e329903887df41343de8429092e2baa181c18d1cae310c2e08da6840327c462187bd26822b2c3bf90010d26301c10042e1803a06341708a1b05fb287c8c689f885c300740c683cb05c2191c23e84cf0d3e1a7417e851514f2274c50289ed105e035493a843516f2187a17ec2fd1dba4e0450484b913be3b846c687610dee1d8c315820f11bd0bf615189f10ba6275a170c01d031a37940af85c108fa45ec1438437086a1a4c31086a71952310c1ed832306ae3e844f88c5f06060b820c6c18d05fa0fbc34982ae8d1310346aa84ec87df007417e8de5242a0fbc50d8a1513f2271c4f080d518be176c40284eb920e3f821f7c18d003a0bf434c83ef1c1a46ac52689e90ba6273a1f7c58103190bf672b818d85e60bf40c682af881a19fc2bd854b00f20abc88083ef08d646e20c6c2f3003a379490a868b09d61a2434889cf13a62d4c0c64691988a27a450085d314bd1a2e6f28a1b142a27e44e389e101aa08649068c5f00da33e48498805183212da344c2fd0a6918fe53b87c30c7d1a0e76f8c59140d14660ba8bea89d742cc90a8a5113fe279c4e69071064633e4823900109d60f6a17ec01d05e60f2c64f883108520bf4276caa9220203bc12e42fd9bca1a9c31e8831242a0bf45288a1513fe279c4e6907107b610dc1918cf909d70d5c2dc82e084a7153c33f41fd923e10e200ec01d0a321a0a00ec01d0a32094c34981fd0b7a173c9738e810f720bbc8d441fd8b0200720f8ca1514523a0452941e383fa201a05dce8118fe3954195842f03c500760f8801d04a6146427580bb0b7a4b9c27687b905dd13ae95580bb25ae194c17186890e7613ac50b451984a60edc0f8823f177a03bc5548429168e06aa129c2530a321a0e97486990d2614d430cc5bd14c63a242e7451984a607c41e58123099e1a6428c861914c60a8c8d5451983e20f2c09182fd0a69133e23e80011026310c50f89d714120c8c448899518b64834167817511fd094e0f88001003a140c13a84cf0a3216f47aa92e7159a40043e18419114a2c3c3418e0d2356173c4158bdf1f36094a341c689142a27e44e38a1717f63f0c83a4519899e007428c85348af328bc4fd8a310f86189a28ccc1f0a061a4c28c80bba5ae20b43dc80ba899f07c4209c3cb024606ac17ec6530d263ebc058882d11160f7a05dc73b171500760f880bb003a0edc11f92e90d2606b200ec1f101760bf400e92e9035b1a6429a90be803b07c417e80bb024614d431490bf003a1a6462281548177133c05d81ad082616f497387b90f86) (ReplayFast.packedGroup 6 0x31c1d180b91452381c1f38535042504662209020817721c41058db7083a0a24111800d017628c43e18ca915f61df431b40bb88820124276400da26a44b40f0844b0ab5002e00e800b001a02ec53c8119145e07fc0848a7722a6467a08cd0031d6102ee006800b003a0d9c05d81ff04ea04249348ce922a632a47aa8acd20023d9420c83550d3246a445288e314c609345c94109a2a604645b8811281770034005801d017606c4220900302924084934810883630bf49704149875a103448582d52226420c6d181ed04ce4c3c0bf83e68177003400e800b075a02ec9348149105a20bc04392d282930034934800b003a1104801902102130a7c57592f8817706ec8a98a3325a6310a006c01d00160eb400680bb145e07fc084814914ee1f0c6328ca909710526528812722a61fe452f8155148104262e091ab14be31949218a768177002c028801c801b002c00e800d017607fc084812706ce3d54566900122a605240d8869912f2389c70641b198ca29840aa8238829327fc4258e26821309d41d6812722a61fe47aa8acd20020d5c42d804f02120524618935c82930984418882d08521ee42e4872f01e613542fc8bdd147904265268a3b0d322ed472e81dc8177003400e800b00a20eb44fd80bb021228c42bc8c64821328a4800812706ce1c3c08492d3145620c431e8155046a08e2084c11502121f7494c41098b8e06746b886b6817702ec2688a3081e31f0c1b6882c817728a409391530ff228ac0aa8a26801b0074005812706ce1704800815f085202ec0ff8f55159a432c0908503050e32a434987c314c20ce4300800d10d902ee00585c102be0074028900106ce4b4c515863d20aa10e2028c36707961104485900301924084654869301e20ad423f87b90f961f243e18831087206c480d81c100322ed43698339147a169c53084f30b49002e00e836700a202ec4e98a0514a20354703800b145e032428a8a7918864134800869f08723a5447d880080170e7406a8931132e3d545668bfd064a400420d83570832265462d889b10b622141fa821f276217442d5800b0bc204242559026819310342208d5507cd02ee028801d0176052408681ff00560324220864720420a7c0f88edd15d628220f8c10d0056204c151827113e2317c6258219100a176c60c81748293014405d801d029249a443a81e3200236440f884610abe22ac1818623073a275a0f8c051017600740a4926910ea078c7b28d91200215e42af81f111560c0a0f1c3ab081a11044858d3702e6120c86a80790626152c58c4149837640040f18f55159a106c1ab88ab060607c40a4839d121a275c306862283e32b348008f55083622ac01582f91d4a07c419f89d686072824310862285f32954a0e8ca90c45078e51982a313f502ee028801d017604340ff802b019210342208d5503c60f9c24b8d27195103260868c09249e278c4e489fb0192316a0f1c40d12160be424b869303c6273217cc1730809078e20684411aaa40041b3882d106218f43dc84390666105c48f86c1176d032640284eb17d502ee00e8051082602ec13a8367200203242308f55159a106445281e3073a0c9468b89d4829327341ce89fe819300740289001082602ec59b827506ce032434f85791eaa1064452814903c60c9468b81f113a9078e76f8a07079a078c87d41f1864a3a9406a899507ea15c20a4c9cd13fe294c5fe8148819302ec416883118ca3b7c69381f113aa0c947f640bb87561fe40f080bb0d3238349ae8a4d2086273a05dc1191061014602880bb20f229e205dc051003a02ec0ff8063145d02ee02880bb14ee17048cf40bb803a0eac06440518176014417c92e103fe0bf66048c9c85f300741d585c107a6023a10dc3cf20990146028838b021a03242e085fd140e383463240c9803a09840f08139011d014605d805103fe272405cd00102be00741b385c125a628ac31e8439123e0a1a028c15f085202ec2ea801d21960484281821b04ea07c402889d51ac2273a028cf5520022b341ab855f005601444168e0d057a46a45fe93d90a010146464802b10561f0c76f8a61064a2ff436280b91d8a014205cc4bf01923bf405c42ef9eaa4004566835719521a4c3e189d501f6298210dc3ab0b8a36ba0f8d00106ce04645188b9318ca0be40d6c69f087105267aa93d90dae2cbc5c987d50a5210cc62787930f6502ee00e806307520072031c441081a469200ec01d1436018c51780bb0b820c0a05dd1ab1b8d0076031801d017600240a481f10ade4ba414881ac83e3052403192e90d260a1a0a4c01d0176002403181270706400417e8063017600740048383200205240938291072a2d4c6c6835710b6013c10d8e8117822a9c3dc81f105de067427d89e883e307c46188a428293007405d800900c6049c1c1900102920bf648c8a11142a284c7aa8acd095e16dc20d83570a1e216c027918f0ba217620a4c009024e2d4c3d6865105fa10bc5e08149154d0bf69858a28843728a46188a2682e304845c38c8e8177018c000802b02e202ec50889f9142a3a947aa8acd20023e6c2c783f50436338205dc171003a049c0318001183e00ac40980bb03fe302492789e313f63bd47878e131dce0b86403867912c102ee0318001183e05c41488275005640046c6904706ae106c20c88b91116229405d89fb07be)) (q (ReplayFast.packedGroup 6 0x282450389fb0dbe3194403869f0d3a0cc45b18f55189d03c60788325023e078c1ce89951b220fd41fb84330862316c58d900103f2163a0f1c9d7161a275208fc3250ce503c65198a310dbe03c45b14059823e002c0068133154a09d402c823f03c636447b281e5857a16dc72c89fd144e474c521411f8016003409981e480631d041d5840d0882242c08c8d371546435415d8147004609640b68daf023e00c20f2caa5195104ce02e800d00161e8409980c9034e04340ff924f13f6272406a81e504022414774420187e62cec262835083cb278c4fd80d5123a1d3c375881306d6289c3dc86af0b6e301c09f81e5059a1e7a0d3c0c90756069c3a093d1045e07a61938200834f1e8402c81a1808e3ba4193854b158608bc0f484ca808f2cec20f8479008e14e408293a1052504ce005805d001a0d9c09981ff0d2620b431e883118ca1ee4199836b0ca63b2a099c00b0f420034099874127a21c0c11784c5097a07340a38ee90342069c4858aa3274203b4251413380160034085805d0dd6202c328813319522edc3e186431a4d04ce09983ab0f423ba459d841f08d236bc610916482671034099405d8016408c1438239001601740afc0e710e901761268693047200341b3815f18864004310863d148a017421c901b176909363498239001a002c552882c847f0eac39a9049098108e600587a10312408c05c896f0472011c2a78c248473002c3d081892046080e05c896f02721dd205ccf4109922cec1e08ee8813b0354883909f07e6080a043c2f703050036005809d001a021c05c811325d21a6429a861925d1044e20e823f08d60fac2b980ef1092357419340b9883a1a0405c823f08d60f22043c00d083a002c774808701770c9c1198f5c810f002c006841d1dd219443d0809d0d262d1c4168c6518ae10a43dc80150bda0a4495287331425003604e800d1bca4854005881303fe02ec0438239049a1a642e781131c1a28ac53189cf13d22934214882b220e427c93a8573041605d475c424d810e14d211ccc43099e2952043c0bb013a021a05dc00d013a07fc00587a1017608e4193854b00e627244fd865117d6493a039c4210a8a01ca11ccee90cfe0fcc32442039dd2082c328813d1e8107d633f857b080902ee005809d001a07fc349882d0f720dac68d8e050162349a04ec00b2046170404e8287017332a43de8fa1143e0bdc531409d801a002c3d085c1013a048426381650eea1ee4843409d801631ec39982870f4232a43dc87750ee605047b4872e801b002c33e827500161bac409800d08fa027405d80b90d261a6434f869d0b9e383453189cf149a044c21a8e890f7a0354883909f06ae0d54167889911c605d410f85e10dce07d4835876881770274006800104ea002c7fe8629040649a432580bb044a310a101c00b1ffa043a04ec00d0016027410181ab0d0a16f2101c69318ca3c0204ec1890f421cd4211809d03560c9c9d18201839a3ba204ec7a10d2632a43dc87731b0e14cc59d809d0c5d06263d085e9085a04820a4ca4314263a0451340bb9412062498b400d801a170429a869301734ba46e784cf0245021e3498ca91b9e133ca0e400d801600742e0800d010e082c117802c801b27e44ff8edf154e0032016c001005a307c1918e05035500b60058349069a0fcc0ca8ee90ca20c9c65486931c0a00b46934087801617043d08f4127a21d0490f87730f720da200ec7a10e6a178a006c0b1035627ea005c01d00160e8c00680b9017629e4621904d010e46aa05dc00b083a007405c9319024e0034438820b1b6e031c1b382010a0600947498119017632745198a630d322dac632863d159a08e205dcbd521ba09c205cc00d003a002c1d18871083a02e405d8a79188641348d5842903de0e0407dc301224102ee006801d001621c410580bb05b2007400588710416003405c8e93023202ec34381490d82080c1f240bb803a002c438820b001a02e47498119029202ec64e893913ae298c34c8831200218f456684290abe0d5c1f280fb0337099c1f340bb803a002c05c83a30d82099c2d1819b267a0e140ce932d08522f448aa40b9803a002c4388db70446093405c8a770176467a126c01d001621c4111800d041636dc05c824d05b332749638a80849b007405d800a8293327451940b9a26a44b4789826108522f4c903400d803a002c438841d029202e40068235049a467c53b400d8016052405c801d10e236dc111800d14ee22b48cf4149803a21c46db841d23c64c64555937d02923a4c15182270ef215a498242a39d26037c11b80770ef2164c29d42718616092c5ea41f183e2091e3ad89868293107400e91e326fa2aac4388db7048e088c2a580df09ae04e63dc8ca88173007400583a310e236dc20e80b9029208d41268b371eaa2b3480091e9083610a4177827105462da409c42a39d262c74699859d070d09c620e80eb0a9e4df2126c3a30b820b646998b690a6a43f499e4235874607c43ad81cb191a44820f8ce93228a117c58e41dd8d82181c0d8c19b206d052605c801d001636dc4388223001a02ec59b8f55159a400420d82ef07cd02ee4568870817300740058871041636dc06383a3083a02ec7498119123a02e45188afb0f861df43ca8ca9104e153c2bd8a2926ca41fc2d58bc7145502e600e800b10e23a4c08c89c91b6e) (ReplayFast.packedGroup 6 0x182028c00b141e277404d8a5b1cfe0e740368a7f128a032490481170756026402887f900c1026e0058a0f0762002c0368a7f00c6482408b8287141e27741ce894504ea170428e8a69123e249c19c80f316aa2a1c36b8ff3162e13842ac406d8016283c1d8800b14fe283c512832300022514409806d024e036c52d809b13ee07fc10c8c5f1dc60d2478780d705c1026e0058a7f00da036c52d809b024e1d3c5078a25064600044a283c3035628e475281331496015429a8a69136e05347098a870e7641240aa81590efa1e5436281d912d204e400c8cfb018e07ac1ab8ad901e63e120acc31b0cbe1ff20aac275062635dc87782bf10d104e65a586f30bb904ce4038e130cf1036e143809b824e002c5078a25064600044a28813013627dc0ff821918be0d240ca80db14b612047458f0f12c1036e0058a0f144a0c8c04d89f718be000410c8349032a049c4a285d50b8229a42288f0b100e3e6c06d86db0925026e3a7800b141e28941918001128a04cc52d84811c0e194c52580cf0afa06e409c809b14d104e609389450be62524083887b150d04ce1e181270e9e002c5078a25064600042e08a6908a20ce40798109095a186c02a815903be11ec932410994d22c142288945149611dc2db892b1cba2ed4733865f059a25a2036c02d0016277453f8a0f144a0c8c0008945035628e45fe803f14b6441c06a8c5b07ea01b47f580990dea14d425484b114d226dc43c409981aa241c7f3405194b61d945fd403f850e00b600589dd141e289417b8e7f1ba229a2006c5b70646301c4018c73181621a2005c00b001a00b420e9023007e36dc4388177018e08ac11987ab01be167c02886411c0e0262028c7ab1dd2135c09c8326807f002c006802d007e01440af809387724d243d5834480a30ee420e868113123e3c9a4833b177a024c03a85b2807f00340168009083a049c0058ee92046194401f8327179e3a6a01fc6931f5e18f43678633030e06e4285402d807e00b4006800b023e01440ff81e31886319497086030f420eb40ec824680a3002c01f802d00a2047c006848b02160c9c0588aa5105a1a6429a91a914c64d7c5864051807e0d9c028802d001a002c08481ff023e28a451389e30b6e3cdc0998a331886413480081ac821300fc016800d001609d40a48aa5023e20b4417810903c905263d080b1064e20941ff40b18f4201cc7748b3b083e11a429c92ca807f05240ff80b1005a00fc0f192e8807f01440a481ff016200b400681550ca20c9c15f800108fa00fc6218c371e0a07347d79001209a310c09381e90326096c6c68ee70a0107a661b8ecc807f000423e8a1f141229540f48699007d07a619186cd0d9e224447e89ab0a0105562068051029207fc0588001005a0034005881310922d7c0aa81ed02e624e450f8a0913e229540d78323018e0d2c1a6821502ea176a0e6c5351c19064e79b86d50666142c19189aa829302c4016814902bf4ba434c8535142e298c7448a2a829300b4006800b0292122c19380550e820f0c0588001081a21245af81ed02e638a40d780c702aa287c5048b4b04160a7414c846d1a8a4cfa0a4c27501620144016800b02be0efc9748149044a36420afc02d0016057c1938821045e133415583e682bf0144091840d0796000423e8275016200b4006800b102621243be8b5f02aa06140f68173143e28245228e59035e0c8c6038803018e0d2c3e582cb10d205d425585e082ab413421485728163002c0168073183e1e840008051001a02c40ff924f13c627ec48e8a110266140c0a38ee90ca23aec0aa86030f8609244738c59159e1c74370843720020baa0aacae31865051e1f98b3b06921314173413380e6049c51381550a6a28aa039c7a10cfe0c9c2a5807281630f0c058848b0e8207a2078c3271dd102c60d587a127461cd40a485b70096011c7748327045e0c7c9a582a921d1012e025828f173e143a028c02d050d00e62a781891dd22cec26485390c6100c62069038805b04cc0068127001600b401c8051006203c420682d5023207b44b78b5f10921c2c262859280a300e4099802d03fe1a4c6218a1f0162295201cc133005a002c0a3869300720174632800d00a2180a0a3c133005a07fc005803900ba1a4c6328a1d0162294a02ec7a10e66346c61993d10fba131425e896f0a9a1de201cc13906d500b60168133001a002c43a81270d26017402a8741129202645588c4314c500b6099800d00161e84016810b028e1a4c6548c651a4e00e4521414789161d0402a8ced0e06144c25e930e805b002c3d0800d078600b4245874100aa33b438181cd028e144c25e8ee903da31ac3288e290032451481c82b8805b1a4c00587a1026620b43dc8773243e3d045618c99041600b476f413382be002c09987a10405057e00681270016057c018c693006232a2099c693001606247fe800d024e017641680318f961f245bb8bb518ae20c40db81930a150036006800b006221c411583e7001a01740188db701de242c0058871046608ac06383a300b232a4703941c80b310743d08ee91bd210942b48592806300340058133006207fc02c811f25c2310c0f1c53525a5047e485817316be15544244059806204cc02c80f19c9e4b8202cc05d026610346548497283900c6099805d001a0d9c0058275154a0164085803101e2)))) (q (q (q (ReplayFast.packedGroup 6 0x15c29a8a69136e0b8c62280fd05661a5c2fd84d500c2292c39992290a5e025404b8597218501862db804d1d32168424f880315ba0a02028c00b008e27dc5128395007e296c01686eb0036194c70385d9093e0144543824923462a349f68f410e06082c0e9827d04f6002418b89dd056604ac065812f06ee3cac36a832d0b6a149a028c41d14b6381c06386eb0e1e190c0c08a68808f00b433e801a807f00b4811801a805b006c20e800b14fe00b46db8871018e082c01f8a5b1c0e3274546804700961054030404b874607c411a4047883a0a241938046807f21c41058db7083a4c640758c9d151a2aac9be8cfd05ae0b748a281ca805b002c53f801b083a289401f89f7072a00b452d804b00a22a1c03086d704921df462c88270fea19442a5827b04161bcc13f40518096002c0168a5b14fe289401f89f7072a006c028800913ba01b454691e1193a1e2431584a90a6a29fc1078a5b128a29a44db82b310f20cbc3a3406d8016006c028800913ba140c387804b005a296c53f8a25007e27dc1ca894503ea14d451c8a69136e0cac62280fd15a6384c15986970bf63e1420c860b161e085c7a58c1880a3002c0168a5b007e27dc00d8765149615b42db8e9913ba42643d6404b801600b452d8a7f144a00fc4fb83950036251424086531c0e3a2c52585d90372002425489dd0566032c3a38c9d00962a1c03087ed0e5a1e5434a88fe80972a3451289dd05ee29a452d82b3018e194c0dc89f714fe1c3c0258a3906561bb4664857d05be197c938404b8d12417c282844306dd00b60168286807f002c00d841d007e011c1db841d25160c9a023cc8f104e1df4030403f80360edc005802d14b601fc703402d8016289401689dd05ee3712016c3830037002c023801b005a482408f802d0036002c904811912de283c2068047007e296c3298e7f0bb2277424f82d50e1607b45af403f805a006c0059209023225bc14f890b0882103402380b9151a00fc543931b28162adc3be823d104e181416880c1071100fe0c1808f069e0ce2016c01b008e002c507810b150e00b4143803f023e28e4025848b064e02c48e98a8c8097002c023801b005a042c5438287023e045c0d38b0d151900fe52d8a8704ea251452581490b6e2a3498d8801156e0bb404c402d8016283c023801b005a292c3a08ffd14b6194c5f589dd00aa454c322402d8016283c023801b02162a1c4a285b7125629a401689dd2006045c2e08a5b0ca6182475d8c570daa0dec34a81e6805b16dc5438275128a39fc2928a5b03122a3498d8ab7059a200471a8ba68037011c0058a0f128a2894000804b151a00b401f805113ee07fc904840d23462a1c1438a5b00da1ccc04d80c7013a30cc4138705097a0c9c4b78229003502762068b5f104207b40b981ae81370c8c4098b4b0696082c10a8175027a1c22036c00b008e012c016803f00a2482454689f7144a0004507828714b610340938323128a292c2db8e471c2a01b4413865118ae1b5447e809b093e12ac38589690416035c5a5409b8a1217842c580d70a1501b62db8e151c8e1034191877d16be20846038803030a07b40b987bf035e031c5a58b7904ee163c1b981c111ed014601f802d0016012c5468a25008e283c4a282750786014452d806d150e4c6c3e78ab7047a0264525848b0e82015419382990536082c1898b811de902662db8f111c6a0b34773886880db00b41e1803f008e01b402a861307cd01b601f8051077e011a028c287007f00b4093800b00962a345078a250646000402386eb128a014401f89f70b8229a42288e6f0672040458291a316122a1c23980e70c22292c93a8e35176a39744b440518646251452d8e070ca6033c7378b09100e11cc0cb81b90ccd00fe005804b151a283c5128323157a002c02580471ffa2894546802d024e292c2e0842d14d2114423b877d176a39746038b050f82142a016c00b00962a345128047141e251440989dd005a00fc4fb81ff23462a1c0a88a4b0b6e38541438a5b0a32441a01fc02d0016283c4ee804b144a011c375894504ea00fc52d910701aa427c1678051150e4c6c6ad813f043e227c773826480a305441df404b808e002c3d0804b241201cc424865100a2296c2ec849f1e8218c44b78569228a164c2828f8680a3002c0008a0f009627dc023920900e60144093874f144a0c8c4a285c10a9229a408487b901ce239c543404b80a2049c02387a10016283c5128323000206241e18a5b00da012c245814701e1012e3d080730016062452593a30b6e012c0d0406d864625143048e070ca6176406781b90afa127c64c8703150e1d0452585b70942329436a866f279e142a028c0470016289450789dd013a296c0438038808f002c5078a7f00da0264005809b14b6014403680472412032448590030ca6057422b4047801629fc04d8a5b00da01441d68127141e251406d80c9022e0484525805522a61fe45348a8700c21df4099865101920eb402388268267138c9ec86d71c263b9c75d85d9123612a434d886a82432514773813281b70eb40938945090218243298a4b22a61fe45348451150e4f6448d409b80da002c53f8a0f01320a1c00580510b8229a4036833901e6026c889920881372d5409084ad0c3605bc9be8a9d0ca2077c5e1405180da002c53f8a0f00a20266546877f0bae) (ReplayFast.packedGroup 6 0x1e4494b8819061a0fcc00e40138006002c0cf8279040e081418282950f22205c86d80130b320f5a00ec00304f206ec023830923fa0b02005c0030016007452c8263026e195c0be401d8006002c00e893114fa47045028a7700e2436c75d881b052a0904020c37b04110076005804b003a014409b865d1f362cdc7cf8956803b000c025800b150a1b5c9ec80411dce3e6c4038329096e0072020c0031282016a005c0030e1e01044ff8a590092000c0208a5914a227fc3c88925190a19ac32b866d026e050c52d8f9f1032028480081d707e6191c0918047142a002c5a9841a80830104502800314fa470477280a121b61f4414a88d500ba29fc18781db0fb60f8202ec00314fa206c1f988d520023ebc9d88d8d0c7a286c34980468083000c02090c70a590106025805d000217fc24d804080bb000c4a0804b00b714b47cd86531c0e18243328e8b03723aec2ec895710c212a460c8fa708e20fd444688dd087d014600182a68097000c8178a0c80930e6c1c881432229011e1f38d55056e117c5f240418006292457a81571d6a16fc7cd87930f2a130a01cc001093617fa018c143145100864b486d4803f000c51b81bb1445007619b86f880273e6c7cf90db100e0ca425b93530df1002e28d824313c1000e009883f1cae000c009883f003a002c17d8049061a012c6e382b0803b004c41f828700160bc2009c003083a004c00f8ee9017620fc00582fb00960ac4349801d0081007e005883f05f6012c15882c10042002c0098207000620fc17d801f02ba00c404981128063194c3b5401f883a2d9419d88ec8027002c02582b1107e0bec009830d1fd214d41ee804b001620fc1e380138026000c00f801d0cfe0abc41083270af60ee47c7822705462ef200ec0030016107441f805105f5004e41f800b078a0b04009819f00960ac400182fb003a0086744830c803b107437b820b1f1e0d741b180ef12c5000e41f80030016007c17d801d00621e8401c869300b60d6200ec00b05f6000c102804b05620c8c00f83090002067c010801d06b2094c14192e50db61b74023405b881a1442023c23b16d6040c669402180160bec00182c1186e170a001c83f0042002c103801f05f6000c018c00b05820bec023800b05f6018c1604021907e002c0cf8207003e0c2402582b105f6017400e83dd06b200c4010840500b501760058205003e0b041848f67033d016642a8ace80af33a427f404b801620fc17d80590582393c02b804b0c6a21c202cc00b00ae20fc17d804b10e208cc11583a3083a3ba48118327040e125c02c4057907e002c17d80570582017411d80639c9e14d202ec00b05f6015c61b82c0809720fc005801f05f6017420e8871009626bc1608c37105e08ec21481ef01f64cf2025c00b05f6017400f8871083a012c0e887c3186a0c7411d405d801608140cf801f0612015c7b382c080af002c00f835901920bec206806300a3125c103401f8016007c2bf40478016155a00fc00b003e0b040288556803f002c0238207003e1bac028823b10261e841ee805703a21cd40858c9919da0ac476c8c4501e6075406e8273075e48ec0d54057803e014400583dd0f4208ec02b82b11db231145f180f303aa09cc3a08ced01ba1c0a02bc01f00a2002c11d90a70291011e00f8051001608ec0c482c11ffa09cc5dc810f03a1007e005857f00a2002c00f81d10f8600d2020cdc70619007e00f883f00160bec028823b0082432c143804388522d9a020c01f07561fe400581bb061a067c1828207077617740638db7040a0c94023401f8016007c160800b00a2088200fc0430e76002c158883f05f6015c020802500aa022c30d84ad0a2e3f4c555807909760c7c9a589a3003d0106028823b03aa03f402e854f04a6010472a830c80bb0144669823a80af20fc00582fb056201441ee823b040e0174018c00b0ca6371c018830c8087002c02883dd008605e4160404380160ac441f82fb00ae01b4045817116760004143800b00da05c41028323100e002c028823b04e616dc0368171040a0c8c0398b6b17820c345b38311085206dc1a0804280e710d43e58d75100101b6005827300a208ec103923b00bb06ac5e0830c80af20fc00582b105f6014411d81d501fa002c0288ed9047501462e0800b107e0bec02889490016081c41f82fb04e648ec29a401d80ae002c00e82fb0b82081c001c35900e61a4c91d827300ba000a02bc01d0016015c036807f040d025636081b10b8d01fe00582fb06b2103424b80c880db015c00e800b00c60d6202bc00b003a0c240cf82fb0562015c02dc97703a1015e00582fb003a0d642e08207081a07d4349923b0ca609cc02b87dd052d015e2ef81410ef614cc317401d80160bec00e81e100a30c740e8401d80160bec10282b1003a07443e18057195201cc0284057801607441918d17033d0146740830c803b17040058205003a002c1588323040e0c140cf8949076a011e4038e131dce0f5a01fc3e314c5002e41f800a805b190c52f401b937e272a005c00b003600b401f8a5b07a2002c02389f7005a006c20e8a2500a2015c54391a3151a02ec774405780a2002c01f804714b600b400d841d00ae002402d8535063201b45af88270ca20c9c1198eb880db0ee40f680e502b5015e01680510016011c4fb8a25072a00fc52d894513ba)) (q (ReplayFast.packedGroup 6 0x2bc2fa868f199623443cc898b018502be096800b02be01761d58bad002e11340b890bb225500c6028812d026e002c32b80310286234440d877d07e6017489880a51719017600881890bd2061a018c01107560844028400b801600c406b80c10162024c2ff8161019e0c8c1248d1d06ee0704028813700ba02645838717100d017601880c102c2033c191800b0bfe02c40288aff0126468c06a824906ee34740e080d7024e17cc02e83cb048a053c1f98d5b069602bc070892e80bb17cc09b81c10182033c19180110dd6035c09380711cc2034432c805d07ee06e4106834b015e19ba068c42b01ae14040d786550b5203420d7c42b01ae1e7c0eb821d218221520b0c031075a014409b844d1e46398c04c4031824e002c0188051025a04dc0b08657035e24d450e89ef0646050c6bd88171036011c5508a310f020fcc540824514c215f44b48bc2835f002c018812700a204b409b86571052058440b881b008e1e6420083f9036211f4132806503ae230c46b80ad035e07160dc8a1713d20c8c1248d1d0afa05ac806843c810711f450889e311ce020a0d8c00b006205840938051025a04dc32b881b07f210041f988170f321e0402388290be6020c23e81b900ca075c47180ad03560c8c6ad8aff0afa19bc02ac53d00aa106a0d5c245143d020e0b08c1f142224744f18aff04ca01941248d1d1186235c1bb81c1029e10f438e80831aee3c4427240318016014401881a1889a0eb400b90031e12392c6d1826d23aa37b2018c051025a113409b83ad0062050c7318a2a80631134791400b824e002c00080110dd6014409b812d0342035c05880cf06462bfc01881ab0246194c75d8807037215f43348670835704dc2e08099006e24ac04d4031816204dc1918aff01ae049c01885f30b8202e43298ebb100e06e42be8670834306841e58051025a04dc005800100221bac13a81270cae11f46a588d109a6206c6bc81b90f2e0194183820903ae06cc46788d711c6223c42f804f035a048c0d58037134e28f40d7c68f13160ce20d6ce07048217640df8ec50a7906ae2f981b90dd617547fe89a7148602b40d4ca1302d60c8c2be824f06ad0686028812d026e002c0938031020f17cc60f812d026e000432b847d11a2050c6a584d31af22844518857d03721e5c57f806503ae238c20d81070a7a01561f88f848093075c434804880170f0c0288137025a113461081a10062005c5d691131b464c3c8ea80190a8e1dcc3be808f0016048c62681a4806300c4058807101320c94347880717c61b5c04d8097032e00dc05c40318352061c3a08055006e00c40a18ab1145506a60a181a79a7228ba0d0c44d0b964d820c9d1b30732081202dc0d501621b7c02d418981e24ee451441878286159a0bec0991402273c80c8a4c806300c44ff41799d0a024a0bbca452246275a0bac78d18a206ca018c031017105ce32b8bb282e344c422492c48007000c0d4416f8006139a0afc0030b5d056e0018268823b000c08e40bf800602fa053c003014d005e001801682b3000c1354069800601a20abc00309f10556001849c82a3000c9fb414d8006203a0a4c0030fd1051e0018f88827f000c9a3413d8006490209cc00309bd04ce0018b8e8257000c57a41218006377208fc00328750466001817c8143000c050411780064642089c0032671043e0018a9e8217000c7e841098006098a081c00323e90406001936a81ff000c8d040fb80064622078c00325810376001883881b7000c939406b800601aa06bc003128103560018a8a819f000c51140c9800609e2060c003141902ee00189da8173000c52c40b180062a1204ec0031525026e0018a488133000c5334097800629f2049c00313e901c60018a368027000c1c740118006004453e8071026e28140a18a2f0016004c32b8db31036111c1f991a481170ce45e18e25176501fe56d857680e3000c0088a7d14fe0034502800b00e246ac52f8c35236e050c1798a2e807700ec1bb4011800600340288137002234e45424011800601fc0068b370dae01440968137001617542e0880f0672249c4958b070d1e03cc27088071f3603fc19283230f2628dc51180112262339a03fc05100e734e409b40718b82002a036c3fd1225018e0fe8b6680bb0c8c2788b4a801b000c006805100ba1f6c09b8a7d0cae04b440d881707e60fe43be8a2f088e072202ec00300a204dc006800714f9003602881371a720032015c447234900360158051025a002c031806d00ba170400187db04ea04dc533868f124e13541468bf504c229242488e671cba003202ec5c100061df40bd85330fb604dc533805d0d1e249c37784d5100e0a345fa832304c21242036c0032876016a031c003005601440968137001617544fa8f6715161f6c0318e910b82000c3878a670d1e249c18d943d09aa121c39285030339018e001812d13ea3d9c54587db19ce04dc3be817b0eea14cc02e80cd02821c9c2ef819c80bb000c533868f124e3e6c31786390cb23bf43628851209e118a02dc003100e389c19185e68097000c53e8a8b23121fa49a08c43209a0bd42c3906b038a2b9a024c2c71001011e3cb8c50803b000c53e82c31515004e00188d114f9002e001800b033e004c1c6800304f2081c86381368027004c0058001033e081c102800304f21e44626800304f2) (ReplayFast.packedGroup 6 0x6600c800100a204dc3ac8b1e8033020402881370032069c051906d21e202be59b8051026e195c58f8e4d02320fec86c84810bb2094462b85b703ae286c402804f0725028e69c843a811724ac0a6401980020ef409b844d1b461c54610801911a236cc2c1912a8107225c0004081804a000203fc0d3000101ee1958df506ea03e40a2406581e2493202dc001074e084201cc475142100de48c87d2806b05dc4f84013982e0002008d00f2115002e001905d0a7e3e42001c33500030044000800b040a004c0288035019204dc32b80030efa0d0c644817b0fb6392c186808900f500d600880cd0001004e00582050192004c09b8657006a1bac032823b194a016c01a800b0026032409b865700ca08ec01c8ca504e60044000838b006e064c7fe8308806f392c226803719e206843f0912b0b3644141c04065806a004400080130716084201ac00b0192004c019c1371a72067a009c00b03a20bec3e1803500160c7417d401180a204dc00580c900220d0c468401180a200cc3ed813700160324008820700260f840ed401180a200cc09b800b0192004407390b50ac900ee2048d8080670044375800b00a204dc10280c90cae00cc01c803b0476329402dc3dd0476081c0648305207a3b9c46887970f3201944678fc3096900e601c80c88077002c0648033040e004c02881371f660912019c051026e002c0648657006600e61a18816806700440058051026e032432b80130b8208ec6528273098e111c7fe803303aa0bdc1588e4b011e46f415b8d5523aa102c2a98fbf0b9900ce00580510b8204dc0648657047632941398ffd088e08140d082b104de0c8c0478d550bca4dc2009c00b0025003621984648017002c01980c100720004067800d06461bac0288137007602643478807032e17dc17b8b050172039c04d85b7176a397426d804f0a1500ee0288033018200ec02d80ba80df269c46388cf06ae1634032405b826e39fc83680b8809f31cc805403b80a204dc01980c10072033c191800b0002003406b812700aa026c2db85c10172194c767860903721b542be848e807300cc060800b007202ec02881371cfe02e4066852b013100e600580330182035c09380390136014409b844d019a02643478339176a399c72e80f3036a25a488980710b9205e201cc0330182002c01c800b00661c3c00686eb0bde039c3998099017237ac04e8643026d00ce0058051025a013c000803308fa016c027803b001601440968033028604dc32b881b07e617040c484471f1a02046bc8e7f14aa1f6c03f40338002003409b80e702862344019873309ea1cac3be80a2809f00ec028812d001601bc02780830bfe06ec0af4083a42a016e3e881371a96050c006865711a235e4019877d0f2e016c0d98889011501be02880cd001500ee028812d0016049c01d8083000201bc041803b024e0144040c12d0fa204dc6a5814308fa002c32b88d11af21e5c0eb80af05d2020485d89690daa16dc72c81db144d02be32b81b908360e4c367898f131606dc6018a128107002c028812d089a020c86585fe8107002c02880cd0076049c096806f826e352c0a1800d0cae134c468877d006635e402d868f06722a544c5405b8aca298a01dc051025a04dc005804f00020034073803b00ab1ccc360807d09ea18545ec87e5217649aa027c051025a04dc00588470bfe003407385ef0077050c019cd4b0cae134c468881b1af206e43cb803316ba2492019c0650366238c44481ad01162932018c6ad086620c2005c031018200cc067800b0176014409b8e7f05ee02e42e08098806700c4060800b01760e7400880b101ae00cc0498051026e39fc05c803b0132016c3478339124e2c1c48f81a501fe03dc27084c702ca068c385877504161ee413d8e37062900ee09b8e7f0b8202e2019c0310182002c05d8051026e39fc05c83ab089a308404740318066002c0188cb5009e24540968a0713f2271450789df18ca1214124869f0d3a201401d404f801600c402881370cae013c50e89d502aa050c3c0881b14622a041f9844705ee35543608a60809f002c018803300a204dc32b8829196a011c40b881b0f321e041f9840107f211f40dc826500ca0c1c10481d71186235c471888f015a022c04181c503560c8c6ad8aff0afa0154238403380a204b409b8275001600c465a80110dd6195c019847d0286354c3e888d11af206e43cb826500ca0c1c0eb889f11c6223c0458a61142e02b41918d5b15fe087c29e81bf069900ce02881370cae04b4414800b006232d40088033143a27540aa83230efa1e643c087971cfe354c0dc857d14a6197c42985e91aee3c445214033806211f42f98051026e195c0968275001632d400886eb008e205c40d87990f0210041fc81b903ae06cc132806510ba22cc46980ad1112236444f88cf035a00cc0918ffd035216dc7888f3b134e1b5417693cf009e1c6410f812f212100ce0058031196a014409b8657102e04b440d84010f32011c23e81d7015a08240dc83f9183e041c5088aff0afa356c20d847101ea3e12018c00b00a204b42268031021a04dc32b80330286134c6a988d1242a1e5c0d988890116060c0be4033826e195c40b881b0efa0fcc05780171aaa103c019806f23a902be09b865710360fe42e08188806301440968137001600c41ce890d0cae))) (q (q (ReplayFast.packedGroup 6 0x177c5e0809880d700a400c8001074614d403580f303360e1201ec09921562d9a016c0010852036c86583a3267a2d1413380f30102260c06381388053000c000803d003200b404f8051026e195c468881b0efa011416986fd01e20ff4037879724be0cac2be807b005235e40dc8a4513e2018452a407b9af224e472c802080df193c00040419576000201ec0b3216a0004059802d163e0fcc2f5808e806f05ec3ed87750b8205047b4828c805b00dc09b802d000d00de0168037013e02a42b640378002027c01691f107e6006414385c11b4a00f41d1803707a6422c89a8b55011a112c666403d805a029a01bc001263200041d191c52116082c06380371ef629044f68bbb13a500de52289d7177627c2016c0b30032027c01b802d033a00f485a8402807b027c01e80b300f6266201ec09f005a067401b8019007a1f6c3938d9b220900f60008037016600f4056804110320fcc0438da500dd021e00080ad008220641f98da5010d02b6592828a807b0004001809f005a067400c80b30746168c90180c701d248540238041102e206433183f306ba082c11b82bf10ae1f4c05a402d806e027c00c80b30e1e00f4878865702322b44016407b972a1f4c1ad403d800200dc00c80b3007a225c056403d80021ebc789844901221f7403b85410eee03b415c91cb007100de04f8019016600f40ce8067006e1f6c0578726806f006403380b30b8200dc4cc406780020e8c0ee403d8032027c059827503c2170403380370fb643c432b88d1007a046440d832b1c8605a476782d303721a5424085b7009e4ec201bc0b3006e01ec53f40b5949627dc5dd89dc80cf2fbc0018817103206645138a29145e0a542578066816704dc02840ab800204dc39987db08de361c65b8725020a13cc2778466813f0004059801900a2039c39981cf0156002422c8137242a02d405b8819102e198c32e8661145227345268a5513ce0fec48f817503ae027a05bc0010efa042c0ad925f0e0a127c115825f19ae205426a85d9239102d600081cf0e6604dc27a807d01b21cac85a8d968167000400c80510156002409b80ad026e13d44a48007026e1f6c14680af91a205043d840ad91a21e444e98a5f05ee286a055c003026e011446840a991aa47c405091c1259e086c70c40a78b5a01ba043c7d30ce901ee8638a5a80df251451c8a6914fe27745128c85008e03f41958c450bf6198c7c283751c02182a01bc0370fa62a5472a405980020f9c1118fc8809b00040ec875b03364cf2020cbef0f221f4c53f403980020e941e9401b9232287c92f87bb1aca1b7c1fe81248033014400d8071003202ec05880d7026e00e405c86531c0e17640dc8ddb01960264020804d019e0cac57f837b0afa01ec2158418809b00041d182108083000409b80b90162035c04b80a702ae33242548f6108e608f446984e5172d00e609b8039010e033a01cc001026e2e74079833920da026200dc0010072014409b801b11a2006490a80410cae2c7c00882d301e239340dc804703ae01340e9805923ca329436080ae809b00040288137163e1d64020401b8002175400c8039242a01043758051026e195c4688b1f0efa0fcc16980a903721e5c05581d3009a3b1c2e081850ace006c0eb8ca5015d013646887971af2195c519918113e2291472c8dd31c9a0cac026804f0afa01bc28640ab8002070c11883b70c0a02aa054c001275e471484581d30456117404640398082006402881370072234490a80010a061bac09b8657163e0fcc16990e101e239340088d790e1a06e43cb8d1511b2075c10488cb016602b405492870d1e4492059ca1d14a60cac2ec8ec5096902a60dc80ad02d64bc42ec8499261212d2008c001026e0e8c5ce821101e6004201cc04100a202a40008051026e195c00c88d1163e1df41698ab90b8200e490a8e4d0f2e06e40eb80af0d1e249c5d980b70c5e3c0424686e302c502be50b885509b102a60008137173a03cc253404180a204dc02081a7166e040c4688db30e9e195c7268b1f02320b4c7c885d90ac206cc10488d909fa0dec19880b307aa1224887404180a2006403f8137034e2cdc32b8e4d11a22c7c16985c1029a0ce43478bb3016a3c0436683d50aba010203fc001173a03cc001813711a20ce4150814c8033000400c8071024e014409b80a90172194c70385d9037201fc05780cf00120cac04d857d0b6e1b54027818f0a1502be000813700b72e7402d80ae80ff000409b812b014e2e7403f80af81e601a2054c00101522b8404581d301a502a600c80b100a204dc05485c1023902a600080e907720094004844d1ec2480c8e58f030495022e00084c701d2186c2f8808f15760b948644019811600640938051026e02bc0e980e111a202a4023879901e2195c72681b900b22cd42db898f01ef1b5434a896880b3290c509892113ca0cac0eb805881e324745148295001502a6000813711a21df41dc937f01522e72070c00107722d0404540d380020ee430740af80020ee40458051026e00245ce805b01e602bc008c001163e0ce41f98011149902be5a080008117000c0288137034e030487880d311a2040c04582a1015d022e04590f081a7014409b80c120da028a068cf6101022e72060c001026e00246d1807f11a21df46d98e4b23aa33c491b922e81030004074837d2405) (ReplayFast.packedGroup 6 0x215a038d0f9000101b6986800080d735740004069a46a0002033c96b0001018600187b680b710440004055a06a0002027d37f000101265968000807b0e8c000402d81d60002014c35f00010096203800080430d4c000401f8466000200ec22b0001006e118800080330edc0004011874a0002007c3b9000100360008009080e0ee400693491312328c1af807501be014409b8b49088e05fc80981eb05fe120a006c009001a014400083b9080e04dc5a4844720263a4c17f8365090603940f58494801b00040048523004a048c0078097013600342408136801b0004004852302460094007809b0256025c06b82750772101c1e5809d01f600347678133256e031c1b2820b02263abc7e6870f003e1e543628d8d03ae012468a814b0f921fcc2748cd8801b000404e80250136025c00680b1028e14d45c18100801f000400485230246014409b865d00120f2c4688c850f2e1e64498800a801b00042038257001d0026006838b00a200640048de500220844000800d003200240288de5173a03cc09b833901860e7c4f44011801a0064004803d00a201cc0254009800200640288137001a006c004805b009d0026000800d0032007400880610012019c02881370cba113c09385d9131e16dc468881b1d9e00bc34a879907fa0082008c0510036004400ec001003600341c58b408037000400c8051026e003400d804f173a03cc08a80688037014400d81270182007200dc0010032014400d8009026e195c46888d50efa067483684030145006e06880008033000400c801b005a01541188051026e0034026802900cb197446885d90efa3ada02ac00d005a00649158051026e013400d90c7005100b6000801b00a204dc012802d00aa026c00080b90462381c32980c70bb2492c75c849f0efa1e8c6038ca1027d01560008051026e006c32b8025005a08c409388d10efa1e5c3cc870b093e019440d83f307fa070c0638f91124a4bd407b925c805b0004012801b00a204dc01680970172120404d402d80020094093801b003b014409b80a10cae234408c8c850f2e1e644988a410b6e263c72180f68037000400c805524462b840098ffd001a013400e802d00a204dc00d83971ba501560068019010648ac0288073009900660008051001a0e2c5ce806b00aa1294028801900da00c200cc00100a2211c7b0823d089a1c5485d8019225601c404b80b1027e43ea038c0510e2a113400c90bb2256001e003813680db0144423807e80d700040018051001a2e74079884706ce09d409b8127004a04541d088b700d62e542b380690cae2344700881b0f2e0ff40eb406b80022e7408a884701e604dc570807f00d1019e4f28395142501868c189e680bf3e7440b806d0cc2075a00ec01d00190156000800d07160f62027c093072a033a026c0cf072e02ea025c093073e02ea01ec9ed073e274a016c9d5072e2872014ca15072e273200ec9c9072e284200cc001258a071a006c02900e20064006803d005a026402581370dd61c3c00e864301710076000801d019e0cac04d81372446024c02680d501ae16dc17b868f1cba2c140278e151cce0872026c0cf013604dc414870f0e9e00dc3be85b7124e2c14603804f09b61d7a025c001001a04dc014802d013200f403880d7003202ac07380d501720074067832b161239bc02580090175012e1958ad3188a059c21586a4805b00f4006802900e20064025804d012641b409b80b9013600b4067832b01ae16dc7038653009e15f436a81b9031e0184285404d8002012c00c803d0dfa32842ba884c805b000432d81bd0059012e0008019007a003409b802900e2035c055805501ce1ccc27a807d19a2035405d80b90e561ee43f280cf047a0cac5848e6f02ce11cc6fa81cf023621540498d970a6e49d43be90c10e0100f6006802900e2006401e80cf0656012c02681370136026405f85b705ee1a3c72e8b0509b6013c0c6404d80520034025809b0be6025c09b818302ad012e0148019001a00f402580990002033c09b800905ee02ea025c029012e01c400c800d007a033c195804b000200a400c8009017613d403880cf0656025c09b80d7100e332408f86db0fb6177c16d823d028214cc7958df50eea03d421581510ad617042dc807901720e4c15f870080971cec8b48aaf01a900f606680318132007600081371d922e72006c02900e2027400680db003a2d1c04e401d819e027429a809916d63d54018904d18fe395419e8085111e22bc00e400d801a00a403d801900d6000404e803d0002196c04e802d226610a42c2882e805b00041d18b45267a2a5c079823d0272303c0b7400d805201ec04e80710032025c7aa800d019e036c1958aa7208e2df43dc8085114e16ea00ec32b031607ec15282c500be4bf2006c029013a01c403d809b1eaa012c353800d0836007404b80d70032019c04c86a316ce07cc01680b880970064014807b0136027404b804b050e02e400083a3009a1df47578c0f1d6901ee014809d00e20064043807b00320204014809d000217bc01e40878002033c00480bb25ee026427a89a0810300a404e8071003201ec04080cf01b62a9c63f8b670f7208f42ef8098810301ec014809d00e2006404080010746025401e4081812e035408f814909ee413203dc029013a01c400c806b019e2a9c63f87b9047a)) (q (ReplayFast.packedGroup 6 0xc00280010685000e005800f0012000c003801b00de3efc09b8013013e005c04081db06e205b45df400980020bec00480050002004411d801b056200643518015040e1974051401580020064008823b002a000a00cc00b0032000a00dc00b0022000c012800f004200f402d844122862e446aa80c502fe044405240118006009400786c10b82021c05083b280070004001822d00a1000e005800f00a202ac009877d000600dc037400f8002001401980050002003c1038011218e067a007c00105f6004400785c104760056021801e8023002c00c800f801e00040028207205e067a007c001050e0bec2e0823b16d6000411d82fb16ce00040028009061a0bec0cf879100be157a005c0050002002c1a1800d80a20004116400b8002014409b81d10016004c00680150476003c13981530009003e00081370562006c11d800f05ee0752007c137001e00740128081088e027c050808d002200a405e832100ea120c0f5817e803b0004002830d01c623440008009000a2bfc103865d0f321e5c40386e302c62eca00dc0010476022c1ee8c4503a9005600680510b82005200bc025048900560028001026e081c4688005026e195c3be86c1003a3ae2009c051001a004c00d8137000200140328206801700140008051026e00f40488657001a002c108823b1c9632941368273009e0dc403684c700810036000800500660142005c001000a004c0228fb3040d00260008304800b0324000c00b000a02e40288001001204dc00680250102057407780870ca62ecc04c400580a2000400480050306003400580bb000e005c06780fd0b82023c07385310126026c01283610129002e005801500a200040048005001a0094040844707d203bc04a806b010e2bc415d400b802a0024000800d0092009c6f2800a802b00340008005001201442e080e7011e14c400380171bca48540118137079600940408447012a05746a2907b018e147c86280350f722fb46b290cd0cc601ca003c08f003a02bc3d180071f7d001600a800d005602c406b800900a200040128081009200140778093019e02548d180d5034a022436087b911ce0262015c0150162002402880010092024c01580d5002e04fc36f8c59019d005600a8001001201440188005009204dc00683cb11a2195c92392e30f2e206c92490b7005e018200ac001006200b4005c051026e011c0048005088e00341e588d10cae48543be87991036018400a800b032206548ea89cd142a04c404185cb15ad00c62e0800100120124028802b002e02040ae813702e600fa016c00d001201240028de4804f0024012800d007a016c04e8067004e2e42010c3e704ce01e200fc0252349004603b801f00a9001e0168068800b0024012800d04aa0272000c051001a000400480050096013402e8030800b014409b8001012e001c05c800d01763a2c06b80090796164400880d5002e037408b80fb084e2abc06781f709520014197878308c61d1c164885b00a61ff43df87c10832194c09a4011800e014400880090102076c0ae868d02b10046000800700a202c404b8009004a111c1f4829f00221eec5754011801a002404080ef088e009406a8d550076029a003c00d000202ec00482870152001c06785c105ee0262003c0c10011000600380bf0001001e004800100ae001c09b80af0fb6023c0a88ded1cee116c2c4400180120084008803914b629440008a5480732fc4010c011004202dc14240218012015c00cc02507ce0adc80f8d550ac62c9c282401180120f2c0108db3050e00442e0801900c6205c8f88a7f128a2a3433186610db21e740394019801a0024012803d010a11045c88e9307d9004602b80211b6617040088275050e003400483cb003201f42a88819015a23543318073219a14547d0807b00e218ec5468129143d0046006800900222d54865803908aa333403f8d2f0051008602b870f001a00241e5874f0b820a1c059805900423794031881713ee25144ee8a690cc6198440c831b123e01cc16782ad2199008600485c1001a023c15b82670426117c9b8802108a5018e0068d39016a274a02cc00d00120f2c9fd879113a6297c35381291ede1f2c0314035801a275c5318a1f01fa00d202bc059000e015a02cc05700b202fe09b80bf0509016600480570057009401540578012030c02c80c100ae2cdc6748db300120f2c40b88190f3a2c440cc80728187030c06580b70211032e061800d027a002402c83cb0182043c59b85c1024204a448f89f7150e239c124814f06f1030e02c828702124c8459b80090796030c4fb8a7f150e4fec798861700e62062061c009004a0f9c6aa901f0852158c41787b915d9020e0128083088a16c2060c02519223a4c04240bf816e04da02cc009001a02cc091801900b202de32e80b7102d027e22182b5013d02de32e80090796206c2ec82d3005e1584005407b8cc6198437b879d00f607dc40340b594be04a450d40b3801202a60128019015102be3ed854280030fbc00040a99d5a000200ac015000101169d780008007000c02240a784ba0002051c00311b502864c48000813f404c000409da116000204ad0c9000102467b08000811b4d24000408783020002042d1c50001020e09d800081032d24000407f811a000203ec091000101ee00184b280f34edc00040738006) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475506 : (runProg 6 (evenMask 217) (s2475506,get4 s2475506 0) p2475506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h96 h105 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475506 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z4053,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R u105 Z2200 105)⟩,⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4153,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u128 (R u96 Z1633 96) 128),Z2374⟩,⟨⟨Z490,Z3896,Z490,Z490⟩,(R u71 Z1142 71),Z1798,Z2583⟩,⟨⟨(R Z631 u69 69),Z3973,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1967 7),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3198 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z4074,Z872,Z872⟩,(R u96 Z1523 96),(R Z2270 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3498,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1013,Z1695,Z2393⟩,⟨⟨Z524,Z3915,Z524,Z524⟩,(R Z1212 u120 120),Z1839,Z2630⟩,⟨⟨(R u70 Z668 70),Z3994,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1396 u32 32),(R u71 Z2003 71),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R u96 Z3297 96) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z4106,Z900,Z900⟩,(R u96 Z1561 96),(R u105 Z2307 105)⟩,⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1060 6),Z1727,(R Z2431 u112 112)⟩,⟨⟨Z562,Z3935,Z562,Z562⟩,Z1280,Z1881,Z2689⟩,⟨⟨(R u7 Z703 7),Z4014,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R u121 (R u105 Z2093 105) 121),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3372,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z4126,Z933,Z933⟩,Z1586,Z2337⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,(R u70 Z1100 70),Z1760,(R u57 Z2502 57)⟩,⟨⟨Z586,Z3951,Z586,Z586⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1924 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u48 Z743 48),Z4033,(R u48 Z743 48),(R u48 Z743 48)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3052,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4058,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1509 96),Z2214⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z4159,Z986,Z986⟩,(R u1 Z1647 1),(R Z2379 u112 112)⟩,⟨⟨Z500,Z3901,Z500,Z500⟩,(R u71 Z1152 71),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1974 7),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3211,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z4079,Z878,Z878⟩,Z1534,(R Z2275 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3517,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1034,Z1701,Z2398⟩,⟨⟨Z528,Z3919,Z528,Z528⟩,(R u57 Z1226 57),Z1847,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,(R u48 Z2013 48),Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4111,Z907,Z907⟩,(R u96 Z1565 96),(R u105 Z2315 105)⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,(R u6 Z1069 6),Z1736,(R u48 Z2439 48)⟩,⟨⟨Z567,Z3939,Z567,Z567⟩,(R (R Z1291 u58 58) u154 154),Z1892,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4018,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u121 (R u105 Z2102 105) 121),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3378,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z942,Z4131,Z942,Z942⟩,(R u128 (R u96 Z1617 96) 128),(R u48 Z2342 48)⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,Z1110,Z1772,Z2511⟩,⟨⟨(R Z601 u5 5),Z3957,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1327,(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u96 Z768 96),Z4038,(R u96 Z768 96),(R u96 Z768 96)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2150 105),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3102 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z4063,Z852,Z852⟩,Z1513,Z2253⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z4166,Z996,Z996⟩,(R u1 Z1659 1),(R u48 Z2384 48)⟩,⟨⟨Z506,Z3905,Z506,Z506⟩,Z1158,Z1827,Z2606⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,(R u71 Z1988 71),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z4084,Z886,Z886⟩,Z1549,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1041,Z1710,Z2420⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3925,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1851,Z2675⟩,⟨⟨Z686,Z4004,Z686,Z686⟩,Z1409,(R u48 Z2022 48),(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨Z919,Z4116,Z919,Z919⟩,(R u96 Z1570 96),Z2329⟩,⟨⟨Z433,Z3642,Z433,Z433⟩,(R u6 Z1076 6),Z1744,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,(R (R Z1295 u58 58) u154 154),Z1905,Z2701⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1431,(R u121 (R u105 Z2109 105) 121),Z2820⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3385,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z949,Z4137,Z949,Z949⟩,(R u96 Z1624 96),Z2348⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,(R u7 Z1120 7),Z1777,Z2551⟩,⟨⟨Z612,Z3961,Z612,Z612⟩,Z1339,(R u70 Z1947 70),Z2742⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),(R Z2169 u122 122),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z4068,Z860,Z860⟩,(R u96 Z1518 96),Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1001,(R u65 Z1679 65),(R u48 Z2388 48)⟩,⟨⟨Z516,Z3909,Z516,Z516⟩,(R Z1184 u32 32),Z1832,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3987,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R u71 Z1997 71),(R u56 Z2768 56)⟩⟩,⟨⟨⟨Z88,(R u128 Z3247 128),Z88,Z88⟩,⟨Z896,Z4089,Z896,Z896⟩,(R Z1555 u32 32),(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3598,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R Z1051 u69 69),Z1720,Z2425⟩,⟨⟨Z554,Z3929,Z554,Z554⟩,Z1272,Z1869,Z2682⟩,⟨⟨(R u7 Z695 7),Z4010,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1413 96),Z2038,Z2806⟩⟩,⟨⟨⟨Z189,Z3328,Z189,Z189⟩,⟨Z926,Z4121,Z926,Z926⟩,Z1575,(R u48 Z2333 48)⟩,⟨⟨Z442,Z3661,Z442,Z442⟩,(R u70 Z1091 70),Z1749,(R u57 Z2493 57)⟩,⟨⟨Z578,Z3947,Z578,Z578⟩,Z1312,(R u6 Z1918 6),Z2707⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2832⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3412,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,Z4148,Z963,Z963⟩,(R u128 (R u96 Z1628 96) 128),Z2362⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,(R u7 Z1127 7),Z1786,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z622,Z3967,Z622,Z622⟩,(R (R Z1347 u59 59) u155 155),Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4048,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u56 Z2875 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),(R u105 Z2207 105)⟩,⟨⟨(R u7 Z297 7),Z3424,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z4155,Z978,Z978⟩,(R u96 Z1634 96),(R Z2376 u112 112)⟩,⟨⟨Z493,Z3897,Z493,Z493⟩,(R u71 Z1146 71),Z1799,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3974,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1968 7),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3199 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4075,Z873,Z873⟩,Z1525,(R Z2271 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1025 u5 5),Z1696,Z2394⟩,⟨⟨Z525,Z3916,Z525,Z525⟩,(R u57 Z1220 57),Z1841,Z2639⟩,⟨⟨(R u70 Z670 70),Z3995,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1402 96),(R u71 Z2004 71),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 (R u96 Z3303 96) 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z4107,Z902,Z902⟩,(R u96 Z1562 96),(R u105 Z2309 105)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3611,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u6 Z1063 6),Z1730,(R Z2432 u112 112)⟩,⟨⟨Z563,Z3936,Z563,Z563⟩,Z1281,Z1884,Z2693⟩,⟨⟨(R u7 Z704 7),Z4015,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1418 96),(R u121 (R u105 Z2096 105) 121),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3373,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z4127,Z935,Z935⟩,(R u96 Z1614 96),Z2339⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,(R u70 Z1102 70),Z1763,(R u57 Z2503 57)⟩,⟨⟨Z590,Z3952,Z590,Z590⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1925 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u48 Z746 48),Z4034,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1457,(R u105 Z2145 105),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3095 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z4060,Z845,Z845⟩,(R u96 Z1510 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3443,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z4160,Z990,Z990⟩,(R u1 Z1650 1),(R Z2381 u112 112)⟩,⟨⟨Z501,Z3902,Z501,Z501⟩,(R u71 Z1153 71),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3978,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u7 Z1976 7),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3231,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z4080,Z880,Z880⟩,Z1545,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3519,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1035,Z1704,Z2399⟩,⟨⟨Z529,Z3920,Z529,Z529⟩,(R u57 Z1229 57),Z1848,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4001,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1406 96),(R u48 Z2016 48),Z2796⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨Z911,Z4112,Z911,Z911⟩,(R u96 Z1566 96),Z2317⟩,⟨⟨Z425,Z3635,Z425,Z425⟩,(R u6 Z1071 6),Z1741,(R u48 Z2450 48)⟩,⟨⟨Z568,Z3940,Z568,Z568⟩,(R (R Z1292 u58 58) u154 154),Z1895,(R Z2698 u120 120)⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u121 (R u105 Z2104 105) 121),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3380,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z945,Z4133,Z945,Z945⟩,(R u128 (R u96 Z1620 96) 128),(R u48 Z2343 48)⟩,⟨⟨Z466,Z3769,Z466,Z466⟩,(R u7 Z1113 7),Z1773,Z2541⟩,⟨⟨(R Z602 u5 5),Z3958,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1328,(R u70 Z1941 70),Z2729⟩,⟨⟨(R u96 Z771 96),Z4039,(R u96 Z771 96),(R u96 Z771 96)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2152 105),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z4065,Z854,Z854⟩,Z1514,Z2257⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4167,Z998,Z998⟩,(R u65 Z1670 65),(R u48 Z2385 48)⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,Z1163,Z1828,Z2610⟩,⟨⟨(R u6 Z648 6),Z3983,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,(R u71 Z1991 71),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z4085,Z889,Z889⟩,Z1550,(R (R (R Z2299 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1043,Z1715,Z2421⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3926,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1235 57),Z1852,Z2676⟩,⟨⟨(R u7 Z688 7),Z4005,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1410,(R u56 Z2023 56),(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z164,Z3325,Z164,Z164⟩,⟨Z921,Z4117,Z921,Z921⟩,Z1571,(R u48 Z2330 48)⟩,⟨⟨Z434,Z3644,Z434,Z434⟩,(R u6 Z1077 6),Z1745,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,Z1306,(R u6 Z1912 6),Z2703⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R u105 Z2112 105),Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3386,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z4138,Z950,Z950⟩,(R u96 Z1625 96),Z2354⟩,⟨⟨Z474,Z3820,Z474,Z474⟩,(R u7 Z1122 7),Z1778,Z2560⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4045,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2170,(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z4070,Z863,Z863⟩,(R u96 Z1519 96),Z2264⟩,⟨⟨Z315,Z3489,Z315,Z315⟩,Z1002,(R u105 (R u65 Z1681 65) 105),(R u48 Z2389 48)⟩,⟨⟨Z519,Z3910,Z519,Z519⟩,(R u96 Z1191 96),Z1833,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3988,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u71 Z1999 71),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4102,Z897,Z897⟩,(R Z1557 u32 32),(R u105 Z2303 105)⟩,⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1053 u69 69),Z1721,Z2427⟩,⟨⟨Z555,Z3930,Z555,Z555⟩,Z1274,(R Z1874 u5 5),Z2683⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1414 96),(R (R Z2061 u112 112) u120 120),(R u56 Z2807 56)⟩⟩,⟨⟨⟨Z190,Z3351,Z190,Z190⟩,⟨Z928,Z4122,Z928,Z928⟩,Z1576,Z2334⟩,⟨⟨Z443,Z3663,Z443,Z443⟩,(R u70 Z1093 70),Z1751,(R u57 Z2496 57)⟩,⟨⟨Z579,Z3948,Z579,Z579⟩,(R Z1316 u89 89),(R u6 Z1920 6),Z2712⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2843⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3413,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4150,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u128 (R u96 Z1629 96) 128),Z2363⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,(R u7 Z1129 7),Z1789,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z625,Z3968,Z625,Z625⟩,(R (R Z1348 u59 59) u155 155),Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4049,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),(R u105 Z2209 105)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3425,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z981,Z4156,Z981,Z981⟩,Z1640,(R Z2377 u112 112)⟩,⟨⟨Z495,Z3898,Z495,Z495⟩,(R u71 Z1148 71),Z1800,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z633,Z3975,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1971 7),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3200 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4076,Z875,Z875⟩,Z1526,(R Z2272 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1027 u5 5),Z1698,Z2395⟩,⟨⟨Z526,Z3917,Z526,Z526⟩,(R u57 Z1223 57),Z1842,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3996,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,Z2005,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z4108,Z903,Z903⟩,(R u96 Z1563 96),Z2311⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3613,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u6 Z1065 6),Z1731,(R Z2433 u112 112)⟩,⟨⟨Z564,Z3937,Z564,Z564⟩,Z1283,Z1886,(R Z2694 u120 120)⟩,⟨⟨(R u7 Z706 7),Z4016,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1419 96),(R u121 (R u105 Z2098 105) 121),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3375,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z4129,Z937,Z937⟩,(R u96 Z1615 96),(R u48 Z2340 48)⟩,⟨⟨Z459,Z3742,Z459,Z459⟩,(R u70 Z1103 70),Z1768,(R u57 Z2505 57)⟩,⟨⟨Z596,Z3955,Z596,Z596⟩,(R Z1321 u122 122),(R u70 Z1935 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u48 Z752 48),Z4036,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1462,(R u105 Z2147 105),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3096 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z4061,Z847,Z847⟩,(R u96 Z1511 96),Z2251⟩,⟨⟨(R u71 Z308 71),Z3445,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,Z4161,Z992,Z992⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z503,Z3903,Z503,Z503⟩,(R u71 Z1155 71),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3980,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,(R u7 Z1977 7),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z4081,Z882,Z882⟩,Z1546,Z2278⟩,⟨⟨Z368,Z3521,Z368,Z368⟩,Z1037,Z1705,Z2401⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,(R u57 Z1231 57),Z1849,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z4002,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1407 96),(R u56 Z2017 56),Z2797⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨Z913,Z4113,Z913,Z913⟩,(R u96 Z1567 96),(R u105 Z2320 105)⟩,⟨⟨Z428,Z3639,Z428,Z428⟩,(R u6 Z1073 6),Z1742,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z569,Z3941,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),(R Z1900 u69 69),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,(R u121 (R u105 Z2106 105) 121),Z2817⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3382,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z4134,Z947,Z947⟩,(R u128 (R u96 Z1622 96) 128),(R u48 Z2345 48)⟩,⟨⟨Z468,Z3773,Z468,Z468⟩,(R u7 Z1116 7),Z1774,Z2547⟩,⟨⟨Z609,Z3959,Z609,Z609⟩,Z1333,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u96 Z777 96),Z4041,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1478 u125 125),Z2156,(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z4066,Z856,Z856⟩,Z1516,Z2258⟩,⟨⟨(R u71 Z312 71),Z3471,(R u71 Z312 71),(R u71 Z312 71)⟩,Z999,(R u65 Z1673 65),(R u48 Z2386 48)⟩,⟨⟨Z510,Z3907,Z510,Z510⟩,(R u56 Z1170 56),Z1829,Z2613⟩,⟨⟨(R u6 Z650 6),Z3984,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,(R u71 Z1993 71),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3245 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z4087,Z892,Z892⟩,Z1552,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3550,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1045,Z1716,Z2422⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3927,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1269,Z1860,Z2677⟩,⟨⟨(R u7 Z691 7),Z4006,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1411,(R u56 (R u48 Z2025 48) 56),(R Z2803 u120 120)⟩⟩,⟨⟨⟨Z187,Z3326,Z187,Z187⟩,⟨Z924,Z4118,Z924,Z924⟩,Z1572,(R u48 Z2331 48)⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,(R u70 Z1086 70),Z1746,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z576,Z3945,Z576,Z576⟩,Z1307,(R u6 Z1914 6),Z2704⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,Z2117,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3388,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z4139,Z951,Z951⟩,(R u128 (R u96 Z1626 96) 128),Z2360⟩,⟨⟨Z477,Z3823,Z477,Z477⟩,(R u7 Z1124 7),Z1780,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z618,Z3965,Z618,Z618⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,Z2188,(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z4071,Z866,Z866⟩,(R u96 Z1520 96),Z2265⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1003,(R u105 (R u65 Z1684 65) 105),(R u48 Z2390 48)⟩,⟨⟨Z521,Z3911,Z521,Z521⟩,(R u96 Z1194 96),Z1834,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3992,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u71 Z2000 71),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3291 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4103,Z898,Z898⟩,(R Z1558 u32 32),Z2304⟩,⟨⟨(R u65 Z399 65),Z3603,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1054 u69 69),Z1722,(R Z2429 u112 112)⟩,⟨⟨Z556,Z3933,Z556,Z556⟩,Z1275,(R Z1875 u5 5),Z2687⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R (R Z2062 u112 112) u120 120),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3352,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z4123,Z929,Z929⟩,Z1578,Z2335⟩,⟨⟨Z448,Z3665,Z448,Z448⟩,(R u70 Z1095 70),Z1752,(R u57 Z2497 57)⟩,⟨⟨Z580,Z3949,Z580,Z580⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1921 6),Z2713⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2844⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3415,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4151,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u128 (R u96 Z1631 96) 128),Z2365⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,(R u7 Z1130 7),Z1794,Z2579⟩,⟨⟨(R Z627 u69 69),Z3969,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1356,(R u7 Z1962 7),Z2753⟩,⟨⟨(R u1 Z806 1),Z4051,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z4057,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1508 96),(R u105 Z2211 105)⟩,⟨⟨(R u71 Z301 71),Z3427,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z984,Z4157,Z984,Z984⟩,(R u1 Z1644 1),(R Z2378 u112 112)⟩,⟨⟨Z496,Z3900,Z496,Z496⟩,(R u71 Z1150 71),Z1812,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3976,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R u7 Z1973 7),Z2758⟩⟩,⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨Z876,Z4078,Z876,Z876⟩,Z1532,(R Z2274 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3505,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1032,Z1699,Z2396⟩,⟨⟨Z527,Z3918,Z527,Z527⟩,(R u57 Z1225 57),Z1846,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3997,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,Z2011,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z4110,Z905,Z905⟩,(R u96 Z1564 96),(R u105 Z2313 105)⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,(R u6 Z1067 6),Z1733,(R u48 Z2437 48)⟩,⟨⟨Z566,Z3938,Z566,Z566⟩,Z1286,Z1890,(R Z2695 u120 120)⟩,⟨⟨(R Z709 u143 143),Z4017,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u96 Z1420 96),(R u121 (R u105 Z2100 105) 121),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3376,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z939,Z4130,Z939,Z939⟩,(R u96 Z1616 96),(R u48 Z2341 48)⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,Z1105,Z1769,(R u57 Z2506 57)⟩,⟨⟨Z599,Z3956,Z599,Z599⟩,Z1322,(R u70 Z1938 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z760 u32 32),Z4037,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R u105 Z2148 105),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3097 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z4062,Z849,Z849⟩,Z1512,Z2252⟩,⟨⟨(R u71 Z309 71),Z3446,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z993,Z4165,Z993,Z993⟩,(R u1 Z1656 1),(R u48 Z2383 48)⟩,⟨⟨Z504,Z3904,Z504,Z504⟩,(R u71 Z1156 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2594⟩,⟨⟨(R u6 Z644 6),Z3981,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R u7 Z1978 7),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z4083,Z884,Z884⟩,Z1547,(R (R (R Z2297 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1039,Z1707,Z2419⟩,⟨⟨Z538,Z3922,Z538,Z538⟩,(R u57 Z1232 57),Z1850,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,(R u96 Z1408 96),(R u56 (R u48 Z2019 48) 56),(R Z2800 u120 120)⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨Z916,Z4114,Z916,Z916⟩,(R u96 Z1569 96),(R Z2326 u125 125)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,(R u6 Z1074 6),Z1743,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z573,Z3942,Z573,Z573⟩,(R (R Z1294 u58 58) u154 154),(R Z1901 u69 69),Z2700⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1430,(R u121 (R u105 Z2107 105) 121),Z2819⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3384,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z948,Z4135,Z948,Z948⟩,(R u128 (R u96 Z1623 96) 128),Z2346⟩,⟨⟨Z469,Z3774,Z469,Z469⟩,(R u7 Z1118 7),Z1775,Z2548⟩,⟨⟨Z610,Z3960,Z610,Z610⟩,Z1334,(R u70 Z1946 70),Z2736⟩,⟨⟨(R Z787 u112 112),Z4042,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1479 u89 89) u125 125),Z2161,(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z4067,Z858,Z858⟩,Z1517,Z2259⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1000,(R u105 (R u65 Z1675 65) 105),(R u48 Z2387 48)⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,(R u56 Z1176 56),Z1830,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3986,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,(R u71 Z1994 71),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3246 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z4088,Z894,Z894⟩,Z1553,(R (R (R Z2301 u41 41) u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),Z3582,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1048,Z1718,Z2424⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3928,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1271,Z1866,Z2681⟩,⟨⟨(R u7 Z694 7),Z4009,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1412 96),(R u56 (R u48 Z2028 48) 56),(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z188,Z3327,Z188,Z188⟩,⟨Z925,Z4120,Z925,Z925⟩,Z1573,(R u48 Z2332 48)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,(R u70 Z1089 70),Z1748,(R u57 Z2490 57)⟩,⟨⟨Z577,Z3946,Z577,Z577⟩,Z1309,(R u6 Z1915 6),Z2706⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1439,Z2135,Z2824⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3390,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z4147,Z952,Z952⟩,(R u96 Z1627 96),Z2361⟩,⟨⟨Z478,Z3825,Z478,Z478⟩,(R u7 Z1126 7),Z1784,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3966,Z619,Z619⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z800 1),Z4047,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u56 Z2869 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z4072,Z868,Z868⟩,(R u96 Z1522 96),Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1004,Z1693,(R u48 Z2392 48)⟩,⟨⟨Z522,Z3912,Z522,Z522⟩,(R u96 Z1200 96),Z1837,Z2627⟩,⟨⟨(R u70 Z667 70),Z3993,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u71 Z2002 71),Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 (R u96 Z3294 96) 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4104,Z899,Z899⟩,(R Z1559 u32 32),Z2306⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3608,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1057,Z1725,(R Z2430 u112 112)⟩,⟨⟨Z557,Z3934,Z557,Z557⟩,Z1277,Z1880,Z2688⟩,⟨⟨(R u7 Z701 7),Z4013,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R Z2063 u112 112) u120 120),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3353,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z4125,Z931,Z931⟩,Z1579,Z2336⟩,⟨⟨Z450,Z3666,Z450,Z450⟩,(R u70 Z1099 70),Z1754,(R u57 Z2499 57)⟩,⟨⟨Z583,Z3950,Z583,Z583⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1923 6),Z2719⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2142 u41 41) u58 58) u170 170),Z2845⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3417,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4152,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u128 (R u96 Z1632 96) 128),Z2372⟩,⟨⟨Z487,Z3895,Z487,Z487⟩,(R u71 Z1139 71),Z1796,Z2580⟩,⟨⟨(R Z628 u69 69),Z3970,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1365,(R u7 Z1965 7),(R u56 Z2754 56)⟩,⟨⟨(R u1 Z808 1),Z4052,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R u105 Z2198 105),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475506 ok2475506)
