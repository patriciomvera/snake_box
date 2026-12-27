import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2457864 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 441393450110713923) (lf 130857454854342)) (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 7315497035) (lf 13429720636300764741676)) (node (node (lf 50031738724379) (lf 16912449553) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 1826967) (lf 15638077617)) (node (node (lf 123705863954585) (lf 13422461000) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 53332555735073) (lf 3162371))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 1630279) (lf 66527500509225)) (node (node (lf 1543675923) (lf 12885426183) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 8707854109071898132676) (lf 139104127590605)) (node (node (lf 4093878293) (lf 138548666662936) (lf 4093878293) (lf 4093878293)) (lf 279256166205636650) (lf 51683221266506) (lf 1153058409375531192)) (node (node (lf 6644097059) (lf 17046683732) (lf 6644097059) (lf 6644097059)) (lf 8523341871) (lf 8302034753247350751392) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 44535120437257) (lf 128108474212521)) (node (node (lf 83418980732527781374738436) (lf 16643981319) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 13893198023) (lf 16040943791)) (node (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 99517145063587) (lf 136354743648356) (lf 99517145063587) (lf 99517145063587)) (lf 35738356162593) (lf 59930162520133) (lf 3277079))) (node (node (node (lf 1679493) (lf 12885426181) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 8560262138234951729288) (lf 495455339820105770)) (node (node (lf 18143619768329) (lf 13422362641) (lf 18143619768329) (lf 18143619768329)) (lf 32988905898004) (lf 14027432137) (lf 16040960209)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 53332690034719) (lf 141304358969569)) (node (lf 56628003282983) (lf 106115557105825) (lf 1062977070777794724) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (lf 216195324652584968) (lf 46734412128323) (lf 1071984270166769830)) (node (node (lf 1695903) (lf 17046741118) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 7315497029) (lf 15906726093)) (node (node (lf 10404368998033204142098) (lf 92369177608216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 15101272265) (lf 1153052362329948336)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 53332622835744) (lf 3227907))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 12027628456416746422278) (lf 128108608659625)) (node (node (lf 3422740499) (lf 688135) (lf 3422740499) (lf 3422740499)) (lf 35737416605737) (lf 6376005711) (lf 69826438324327)) (node (node (lf 10537361557) (lf 105564391079976) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 51683154018330) (lf 8389492796)) (node (node (lf 11476983971) (lf 15704342618) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 9445746396616225063072) (lf 3244303))) (node (node (node (lf 237585) (lf 1106053) (lf 237585) (lf 237585)) (lf 1053937981860438178) (lf 468418346611163144) (lf 136904835670185)) (node (node (lf 98966516703364) (lf 17046683655) (lf 98966516703364) (lf 98966516703364)) (lf 417827) (lf 16040714439) (lf 17114718415)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 68725718556701) (lf 69826371108926)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 35738289045536) (lf 59930162274341) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 1089620) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 50032947060803) (lf 130857723322538)) (node (node (lf 17593863946248) (lf 737297) (lf 17593863946248) (lf 17593863946248)) (lf 103366241058964) (lf 51132995510293) (lf 16040927409)) (node (node (lf 53328528793625) (lf 138550948364346) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 69825364451359) (lf 141304358772929)) (node (lf 6912598055) (lf 141300197695665) (lf 61029808365607) (lf 3309867)))) (node (node (node (node (lf 10872733828) (lf 3244363) (lf 10872733828) (lf 10872733828)) (lf 468400752277356552) (lf 55531042054213) (lf 57731273498697)) (node (node (lf 139273) (lf 10200743943) (lf 139273) (lf 139273)) (lf 11879702695) (lf 14832738507) (lf 130307900350637)) (node (node (lf 12483526811) (lf 109961363914776) (lf 12483526811) (lf 12483526811)) (lf 864792845361676440) (lf 14564270233) (lf 802866)) (node (node (lf 8265006124671624773776) (lf 139651399532616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8523358271) (lf 123710025113761) (lf 3178761))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 29138736029715) (lf 15033171975) (lf 29138736029715) (lf 29138736029715)) (lf 11879702697) (lf 7449731147) (lf 69826438324271)) (node (node (lf 12684894365) (lf 123156577386536) (lf 12684894365) (lf 12684894365)) (lf 103366643761306) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 55528088969251) (lf 125359358771296) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 6778806307) (lf 3178773))) (node (node (node (lf 630813) (lf 10200743941) (lf 630813) (lf 630813)) (lf 3020251173) (lf 110514274869385) (lf 61030211084363)) (node (node (lf 2080579607) (lf 11274616849) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 53331750412365) (lf 131407411994799)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 68723839311901) (lf 139103322218653) (lf 140754602934462)) (node (node (lf 6641602578041397330052) (lf 138554169589866) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421857) (lf 486444291670442020) (lf 3244321))) (node (node (node (lf 385031) (lf 15033475168) (lf 385031) (lf 385031)) (lf 12684992677) (lf 12175256455500821782594) (lf 1941613)) (node (node (lf 101715631349911) (lf 15301640209) (lf 101715631349911) (lf 101715631349911)) (lf 4228177943) (lf 50583239688212) (lf 17248919785)) (node (node (lf 53330676293661) (lf 12885639232) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 15101321375) (lf 17249050849)) (node (lf 127005338443943) (lf 9445602264933595545760) (lf 495453140528414758) (lf 3260721)))) (node (node (node (node (lf 303109) (lf 3244369) (lf 303109) (lf 303109)) (lf 101716705222821) (lf 97926681115943859833552900) (lf 57731273269289)) (node (node (lf 1187977) (lf 12080021511) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 15906513101) (lf 15906676941)) (node (node (lf 6241361947) (lf 125354526933016) (lf 6241361947) (lf 6241361947)) (lf 1116998273120665752) (lf 136904298930329) (lf 140754200363192)) (node (node (lf 3422855203) (lf 15435874388) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 123709890961569) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 1646665) (lf 15638241481)) (node (node (lf 46731190542357) (lf 15435874311) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 14027448523) (lf 13503584176538449985582)) (node (node (lf 14832607389) (lf 136350717116456) (lf 14832607389) (lf 14832607389)) (lf 35738222026797) (lf 68725718605901) (lf 140754468700348)) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 7181459523) (lf 3326229))) (node (node (node (lf 1417361) (lf 12080021509) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 128107668906181) (lf 59930564976683)) (node (node (lf 86871620378758) (lf 12482723857) (lf 86871620378758) (lf 86871620378758)) (lf 33538661720085) (lf 12396644407632502292496) (lf 140203773452463)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 138553297830044) (lf 17249067261)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 141300197744817) (lf 129757943210148) (lf 3227941))) (node (node (node (lf 9961593105864873607174) (lf 15436128358) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 15705145547) (lf 68726792478797)) (node (node (lf 7969822186296669536392) (lf 15704342545) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4161060886) (lf 1777815) (lf 17248919729)) (node (node (lf 87046201075363972919820304) (lf 128655746220096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100905971885) (lf 17114587295) (lf 17249018049)) (node (lf 1035923583082487942) (lf 4765294659) (lf 495452590436827174) (lf 3277117))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (lf 26940786663433) (lf 1613893) (lf 130857454854310)) (node (node (lf 1433735) (lf 16912449541) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 5436448837) (lf 13429788191944845393964)) (node (node (lf 50031738740763) (lf 16912621692) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 1630359) (lf 1153052362330144976)) (node (node (lf 123708011454623) (lf 13422510152) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 53332622934096) (lf 3187075))) (node (node (node (lf 1613957) (lf 3244383) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 56629748359235) (lf 15638257893)) (node (node (lf 1812111379) (lf 12886007872) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 1695823) (lf 139104127590573)) (node (node (lf 6241361941) (lf 139648178307096) (lf 6241361941) (lf 6241361941)) (lf 279256166205636634) (lf 51683221266458) (lf 2072701)) (node (node (lf 3615787041520735256611) (lf 15033172058) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8523341855) (lf 9445746397716005191840) (lf 3326221))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167055019) (lf 468418346611163204) (lf 16712016073)) (node (node (lf 83418980840616371454885892) (lf 16644104312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187619) (lf 14966972619) (lf 17114718439)) (node (node (lf 6375612447) (lf 109963242962996) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 68725987057741) (lf 8523726942)) (node (node (lf 125905424130211) (lf 138553766936676) (lf 125905424130211) (lf 125905424130211)) (lf 35738221944865) (lf 59930162520101) (lf 3293463))) (node (node (node (lf 1417373) (lf 12885991488) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 8560262142083443769480) (lf 495454789460115498)) (node (node (lf 18143619751945) (lf 13422960712) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524836) (lf 15101206733) (lf 16040960177)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 69825498701903) (lf 141304358969537)) (node (lf 6912548903) (lf 141300197728433) (lf 1892455) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372964) (lf 55531042021443) (lf 130857387475110)) (node (node (lf 1695919) (lf 1187847) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 7315628109) (lf 15906726061)) (node (node (lf 10404369013426501156891) (lf 98966247473176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136902151184553) (lf 16711950553) (lf 1153052362061512880)) (node (node (lf 123708011454617) (lf 128656283091016) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956091) (lf 53332488618016) (lf 3260675))) (node (node (node (lf 319495) (lf 3309923) (lf 319495) (lf 319495)) (lf 1400875) (lf 12027736546106405347334) (lf 16712016103)) (node (node (lf 3422773267) (lf 1106004) (lf 3422773267) (lf 3422773267)) (lf 11215841098488869093392) (lf 7449747535) (lf 61030076833871)) (node (node (lf 12684861595) (lf 109962437656616) (lf 12684861595) (lf 12684861595)) (lf 104466222637226) (lf 1810525) (lf 8389361724)) (node (node (lf 93469629776035) (lf 16643981402) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117051) (lf 6913040483) (lf 3260687))) (node (node (node (lf 368657) (lf 1187845) (lf 368657) (lf 368657)) (lf 1053944579064430763) (lf 468418346611146760) (lf 9150634525732254580904)) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (lf 417811) (lf 16040845519) (lf 17114718383)) (node (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 105180088500219139439820828) (lf 141304358756543)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 35738154827808) (lf 486445941139456068) (lf 3277083))) (node (node (node (lf 253969) (lf 737285) (lf 253969) (lf 253969)) (lf 11879686309) (lf 58829979623499) (lf 1071986469458493610)) (node (node (lf 17593863929864) (lf 1187930) (lf 17593863929864) (lf 17593863929864)) (lf 846777897163456660) (lf 6174711876) (lf 17248936145)) (node (node (lf 53330676293663) (lf 139650460008506) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 12913153249393756454942) (lf 17249050873)) (node (lf 88859811084653856798556166) (lf 141300197630113) (lf 56631493189671) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 270353) (lf 10201653272) (lf 270353) (lf 270353)) (lf 12819243183) (lf 15906480331) (lf 139104127639757)) (node (node (lf 1286173) (lf 10201235480) (lf 1286173) (lf 1286173)) (lf 1116998273120764072) (lf 16711884953) (lf 2039929)) (node (node (lf 1335331) (lf 737364) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 141302345490593) (lf 3211529))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 15503794375) (lf 136904835915945)) (node (node (lf 46730922074131) (lf 15033491552) (lf 46730922074131) (lf 46730922074131)) (lf 12953460911) (lf 6375989319) (lf 69826438291535)) (node (node (lf 14832378013) (lf 125355600674856) (lf 14832378013) (lf 14832378013)) (lf 104466155389082) (lf 51133398294605) (lf 139104127525053)) (node (node (lf 55528894275619) (lf 126458870415456) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 7181492323) (lf 3195157))) (node (node (node (lf 630829) (lf 10201636888) (lf 630829) (lf 630829)) (lf 4094009387) (lf 128107132035271) (lf 61030211084331)) (node (node (lf 2080563219) (lf 11275477032) (lf 2080563219) (lf 2080563219)) (lf 33538661834789) (lf 53331750412361) (lf 140203773485263)) (node (node (lf 10805829783) (lf 138550545711156) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 138553499295948) (lf 1153061708313116862)) (node (node (lf 8412490009117514285188) (lf 139653681234026) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 486445941139210276) (lf 3277089))) (node (node (node (lf 647175) (lf 15301640197) (lf 647175) (lf 647175)) (lf 15906218149) (lf 12175328513094859710530) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 15302008932) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4161159206) (lf 50583239688212) (lf 15906709713)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 140202833862863) (lf 17249050817)) (node (lf 127005338427555) (lf 9445602264933595480224) (lf 4058752127208773959718) (lf 3309873)))) (node (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (lf 97318121808009) (lf 125907840344261) (lf 66527500738633)) (node (node (lf 1319057) (lf 12080701492) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 14832738501) (lf 15906676909)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 136903761928345) (lf 140754200232120)) (node (node (lf 6644080675) (lf 15704342612) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 123709890896033) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 3309935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 44535120453701) (lf 15638241449)) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (lf 12953460905) (lf 14027448519) (lf 16040943847)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 68725718605853) (lf 139104060407996)) (node (node (lf 55528894341157) (lf 139653010145376) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 7181459491) (lf 3162391))) (node (node (node (lf 1679505) (lf 12080685108) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 8560262142083443769540) (lf 61030076801099)) (node (node (lf 1253401) (lf 12483436602) (lf 1253401) (lf 1253401)) (lf 32988906012708) (lf 14027448521) (lf 9372022478413690945710)) (node (node (lf 12819095707) (lf 12482936890) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 1826911) (lf 141304359002337)) (node (lf 2751782947) (lf 106115557171377) (lf 1062977070777794724) (lf 3309861))) (node (node (node (lf 1302673) (lf 15704342533) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 15705161931) (lf 68726792478765)) (node (node (lf 7969822190145161576584) (lf 15704662122) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088216215574) (lf 14967054535) (lf 15906513073)) (node (node (lf 106113677910173) (lf 136352327729216) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 1144037465621381278) (lf 141303956119745)) (node (lf 1035923583015338118) (lf 5033730115) (lf 131407277777063) (lf 3309887))))) (node (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 46734143692867) (lf 1071984270166769830)) (node (node (lf 1695879) (lf 16912523388) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 7315529805) (lf 15906726117)) (node (node (lf 50031738707987) (lf 17046683665) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 14966907031) (lf 1153052362330144944)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 53332622934048) (lf 3195139))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 56630151028807) (lf 136904835916005)) (node (node (lf 3422724115) (lf 13422362631) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 5436465227) (lf 9298226494919463764140)) (node (node (lf 6241624093) (lf 98967321215016) (lf 6241624093) (lf 6241624093)) (lf 270248416591036442) (lf 423388948615217178) (lf 68726792364093)) (node (node (lf 11208532131) (lf 15301640282) (lf 11208532131) (lf 11208532131)) (lf 96114251527134608856825886) (lf 9445746397716005126304) (lf 3162383))) (node (node (node (lf 7379382255801213173892) (lf 1105925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 360328107062231048) (lf 16712016041)) (node (node (lf 99516339658901) (lf 16912449543) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 16040714443) (lf 16040911055)) (node (node (lf 2080595991) (lf 12080283700) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 68725987057693) (lf 8523726910)) (node (node (lf 99517413499043) (lf 139653278580836) (lf 99517413499043) (lf 99517413499043)) (lf 35738289143856) (lf 55531981545509) (lf 3162395))) (node (node (node (lf 1679517) (lf 13422862408) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 8560262142083443753096) (lf 131407546245323)) (node (node (lf 17593863946260) (lf 688145) (lf 17593863946260) (lf 17593863946260)) (lf 103366442524820) (lf 15101206729) (lf 17248936169)) (node (node (lf 1318945) (lf 128655343566906) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 69825498701855) (lf 17249067233)) (node (lf 3154436131) (lf 141300197728417) (lf 57731273482279) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 468396903785332744) (lf 46734412161093) (lf 1908841)) (node (node (lf 927837191354318982) (lf 1105937) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 14027432139) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 15101272217) (lf 1153051262549885104)) (node (node (lf 7084274890716363292816) (lf 136352864600136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362592303) (lf 141302345490653) (lf 3326211))) (node (node (node (lf 581639) (lf 3178861) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 12027736546106338197510) (lf 15638257865)) (node (node (lf 225194276496244755) (lf 737287) (lf 225194276496244755) (lf 225194276496244755)) (lf 11215908654132681342992) (lf 5302214727) (lf 61030076833839)) (node (node (lf 14832345243) (lf 11274977320) (lf 14832345243) (lf 14832345243)) (lf 104466222637210) (lf 53332555817045) (lf 68726725247036)) (node (node (lf 1351717) (lf 16912449626) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 7181475939) (lf 3293455))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 1417261) (lf 114912455614661) (lf 1925227)) (node (node (lf 17044108140563) (lf 10200743953) (lf 17044108140563) (lf 17044108140563)) (lf 3959840803) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 68723839311925) (lf 105181121517887267174711324) (lf 140754603065566)) (node (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 486445941139456036) (lf 3178785))) (node (node (node (lf 385041) (lf 1089626) (lf 385041) (lf 385041)) (lf 12685025453) (lf 58829979639883) (lf 129758144315562)) (node (node (lf 88520954929301) (lf 15033171985) (lf 88520954929301) (lf 88520954929301)) (lf 4228276263) (lf 6174711828) (lf 17248936113)) (node (node (lf 35736342732825) (lf 109964048269376) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 15101321423) (lf 141304224751841)) (node (lf 96218610196643) (lf 7121298999747529801888) (lf 61029808136231) (lf 3211569)))) (node (node (node (node (lf 73733) (lf 3178833) (lf 73733) (lf 73733)) (lf 101716168335525) (lf 97926090784102505085681668) (lf 66527500755017)) (node (node (lf 401425) (lf 11274616839) (lf 401425) (lf 401425)) (lf 16040468655) (lf 14027432133) (lf 139104127639725)) (node (node (lf 1946378261) (lf 10201284632) (lf 1946378261) (lf 1946378261)) (lf 1116998273120764056) (lf 136904298930377) (lf 141303956054201)) (node (node (lf 2617548835) (lf 15033172052) (lf 2617548835) (lf 2617548835)) (lf 69823350956063) (lf 123709890961617) (lf 3227913))) (node (node (node (lf 1630343) (lf 3211631) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 15503843527) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 15301640199) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 7449731143) (lf 69826438291503)) (node (node (lf 12684861589) (lf 126455112319016) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 68725718605909) (lf 140754468831452)) (node (node (lf 29140078370853) (lf 128657893703776) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299262110) (lf 6913024067) (lf 3227925))) (node (node (node (lf 9887797121271134814212) (lf 11274616837) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234859) (lf 128107668906183) (lf 59930565173323)) (node (node (lf 10256524826167014998022) (lf 12080021521) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834773) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 12819112095) (lf 139650057355316) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 123160135041180) (lf 140203706269886)) (node (node (lf 8412526040113556504708) (lf 138555109113976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744825) (lf 130307497435301) (lf 3326241))) (node (node (node (lf 385055) (lf 15301910628) (lf 385055) (lf 385055)) (lf 15906349229) (lf 129206509478091) (lf 59930565189709)) (node (node (lf 7969714099905612644488) (lf 15435874321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4161159190) (lf 1827033) (lf 15906709681)) (node (node (lf 87045020344130017658339344) (lf 125357211287616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472877) (lf 140202833862815) (lf 141304224555201)) (node (lf 783718705347707014) (lf 9445602264933327044768) (lf 468430992672604198) (lf 3178813)))) (node (node (node (node (lf 1122437) (lf 3178845) (lf 1122437) (lf 1122437)) (lf 101716705222793) (lf 112163609419908) (lf 66527500738601)) (node (node (lf 1450129) (lf 12482723847) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 15906480325) (lf 16980484301)) (node (node (lf 4093911069) (lf 128653061865496) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 52233044189211) (lf 136904768684216)) (node (node (lf 2886000675) (lf 16643981396) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 123709622460577) (lf 3244301))) (node (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 46732801187861) (lf 15704342535) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 14966989007) (lf 17114718443)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 53332555767885) (lf 1153060608667254972)) (node (node (lf 88253503491431971867082756) (lf 126459138850916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356260913) (lf 106993846205060452603936802) (lf 3211543))) (node (node (node (lf 1286277) (lf 12482723845) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 7969930299079227113608) (lf 61030076801067)) (node (node (lf 18143619768341) (lf 12885426193) (lf 18143619768341) (lf 18143619768341)) (lf 32988906012692) (lf 15101206735) (lf 16040960233)) (node (node (lf 14966579355) (lf 12482986042) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 53332690034767) (lf 141304359002305)) (node (lf 56627600613411) (lf 106115557171361) (lf 127558718357668) (lf 3211559))) (node (node (node (lf 1433745) (lf 15704563818) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1679437) (lf 68726792429645)) (node (node (lf 7969822190145161560200) (lf 16643981329) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703145) (lf 14564253847) (lf 17248886993)) (node (node (lf 123705863954589) (lf 138551351017536) (lf 123705863954589) (lf 123705863954589)) (lf 7084401006900703232156) (lf 1843297) (lf 17248821441)) (node (lf 1384489) (lf 6644342851) (lf 128108608413863) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 55530236715075) (lf 127558852591782)) (node (node (lf 1433759) (lf 17046683653) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 6241755205) (lf 16980484331)) (node (node (lf 10404224882845128286226) (lf 17046839422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 122060287819926) (lf 1071986469257216176)) (node (node (lf 123705863938201) (lf 125357748158536) (lf 123705863938201) (lf 123705863938201)) (lf 4362592315) (lf 436900847076114464) (lf 3219847))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 56630151012419) (lf 128108608659657)) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (lf 35737416622121) (lf 5436465223) (lf 1957999)) (node (node (lf 10805813403) (lf 102265856147496) (lf 10805813403) (lf 10805813403)) (lf 279255615845777434) (lf 50583642390554) (lf 8389492828)) (node (node (lf 11476967587) (lf 15435874394) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 9445746397715736690848) (lf 3211535))) (node (node (node (lf 7379454313395251101828) (lf 1089543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 468414498119122952) (lf 15638012073)) (node (node (lf 85772108734596) (lf 16912539772) (lf 85772108734596) (lf 85772108734596)) (lf 483379) (lf 14966972615) (lf 16040911023)) (node (node (lf 4228112411) (lf 12080332852) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 68725718556749) (lf 8523595838)) (node (node (lf 125906229436579) (lf 128658296356966) (lf 125906229436579) (lf 125906229436579)) (lf 35738289143840) (lf 59930430971973) (lf 3195163))) (node (node (node (lf 1679533) (lf 688133) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 1663051) (lf 130857723322570)) (node (node (lf 13745371906056) (lf 1187924) (lf 13745371906056) (lf 13745371906056)) (lf 101167217803412) (lf 8265082710607389065360) (lf 16040927441)) (node (node (lf 35736342749209) (lf 136351925076026) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665309) (lf 69825364451407) (lf 17249067201)) (node (lf 6912532515) (lf 106115288670369) (lf 61029942616103) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (lf 468400752277372936) (lf 55530505183301) (lf 66527500755045)) (node (node (lf 1187857) (lf 1187975) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 13758980293) (lf 130307900350669)) (node (node (lf 10604478619) (lf 105563317338136) (lf 10604478619) (lf 10604478619)) (lf 136901614182553) (lf 16711885001) (lf 811059)) (node (node (lf 8264866511433774596240) (lf 138551887888456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592287) (lf 141302345490641) (lf 3350935))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 13893181639) (lf 15638257833)) (node (node (lf 1220629) (lf 1106010) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 6375989323) (lf 69826438324303)) (node (node (lf 10805813397) (lf 11275026472) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 53332555817037) (lf 68726725247036)) (node (node (lf 29139809902627) (lf 17046683738) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117023) (lf 6778806339) (lf 3326223))) (node (node (node (lf 368669) (lf 1187973) (lf 368669) (lf 368669)) (lf 3288703019) (lf 119310502125765) (lf 61030211084387)) (node (node (lf 1677910035) (lf 10201735192) (lf 1677910035) (lf 1677910035)) (lf 3959840787) (lf 1712209) (lf 131407411994831)) (node (node (lf 6375858207) (lf 128654940913716) (lf 6375858207) (lf 6375858207)) (lf 68723839311917) (lf 139103322218701) (lf 140754603065534)) (node (node (lf 125906229502117) (lf 136355146301546) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 468429893160960036) (lf 3211553))) (node (node (node (lf 647185) (lf 15033171973) (lf 647185) (lf 647185)) (lf 15906250925) (lf 58829979607107) (lf 130857655943338)) (node (node (lf 84122774184073) (lf 15033573472) (lf 84122774184073) (lf 84122774184073)) (lf 3422871575) (lf 5704810516) (lf 16040730801)) (node (node (lf 53328528777241) (lf 12885590080) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 17114603743) (lf 141304224751809)) (node (lf 127004935774371) (lf 9445602264933595545776) (lf 495453140528414790) (lf 3244337)))) (node (node (node (node (lf 172037) (lf 3211601) (lf 172037) (lf 172037)) (lf 101716705222823) (lf 97926681079912863791333380) (lf 66527500754985)) (node (node (lf 663569) (lf 11275395112) (lf 663569) (lf 663569)) (lf 11745452199) (lf 14832771277) (lf 16980484325)) (node (node (lf 4093878299) (lf 123155503644696) (lf 4093878299) (lf 4093878299)) (lf 1116994424494424216) (lf 123709622395033) (lf 140754200363224)) (node (node (lf 2885984291) (lf 15301640276) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 141302345474265) (lf 3260681))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 10994736881380318609451) (lf 1035941177416278150) (lf 16712016101)) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (lf 11879686313) (lf 7449862223) (lf 13503516619794991923246)) (node (node (lf 14832345237) (lf 128654135607336) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 51133398294557) (lf 140754468831420)) (node (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287591070) (lf 6913024035) (lf 3277077))) (node (node (node (lf 1286289) (lf 11275378728) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 128106595147913) (lf 59930565173291)) (node (node (lf 10671562903) (lf 12080783412) (lf 10671562903) (lf 10671562903)) (lf 29140480991253) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 95507501207548606221221916) (lf 138553499295900) (lf 141304359002361)) (node (node (lf 8412526040113757855876) (lf 139654620758136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691323553) (lf 129757943210180) (lf 3195173))) (node (node (node (lf 647199) (lf 15435874309) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 13826097355) (lf 59930565189677)) (node (node (lf 7969822190145161576596) (lf 15436226662) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3355754518) (lf 1777863) (lf 17248919761)) (node (node (lf 87046200935750735069642768) (lf 126456722931776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472861) (lf 17114587343) (lf 17249018081)) (node (lf 1035920284480454790) (lf 9445602263833815416992) (lf 495453140528185382) (lf 3195197)))) (node (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 125358017388676) (lf 57731139051561)) (node (node (lf 1712273) (lf 12483354682) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 15906611405) (lf 16980484269)) (node (node (lf 6241394717) (lf 136349643374616) (lf 6241394717) (lf 6241394717)) (lf 34638576115739) (lf 51133398212635) (lf 1153058409375531192)) (node (node (lf 3422871587) (lf 16912449620) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 9445746397716005191888) (lf 3260685))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082649251) (lf 44535120453641) (lf 136904835899561)) (node (node (lf 83417800140907063963435012) (lf 15704580202) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434227) (lf 16040730831) (lf 16040943823)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 68725987057749) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 128658162139236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356260897) (lf 1876069) (lf 3227927))) (node (node (node (lf 1417349) (lf 12483338298) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 8560226109437932765320) (lf 495455339820105802)) (node (node (lf 13745439023113) (lf 12886089792) (lf 13745439023113) (lf 13745439023113)) (lf 29140413874196) (lf 123709085556937) (lf 17248936173)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 69825498701915) (lf 17249067257)) (node (lf 3154452519) (lf 141300197728441) (lf 129757741613220) (lf 3227943))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 5167996997) (lf 68726792429613)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 1827015) (lf 17248886961)) (node (node (lf 106113677910169) (lf 139650862661696) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 53332690051105) (lf 9482770506747171569856)) (node (lf 26940786663461) (lf 5033746499) (lf 131407143297191) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p2457864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238c39685090a7e23ba5b1c5111686238a5adc5f311a606e446b81ad16b6233c28888e311ce10441738b61815e13ba5afc38705e92d6e2f98b5b11a52d5e19a837316ae237a5adc1b911ae06b447382e3066a0dcc46f8b5b015e0b9a5aec5ad0cea104c2e54b5b96ae23bc28488e316b310442774b5782e60f2c10380ea96a317cc46988fb0b5a2cdc28788e311ce187c2e586710ce6240c5a8852b09d52d56315876b0e312d4e445884b011e02cc05c89ea96a31dac39a4b4f858e1c425a6c17311bd2cde2878b3696970e441794b49857e1c42599c2f905ee0e4415f8b328f0b210c3c24b4182e227c64f880788be706b42f988f7013a0264317822303de223e447884f00212ce604f809d00b601643618a2d0d4a1c1a598c25d04ae0f2a3c3c2bf05e917ce0d688fb0b5a2ce459885f311ae06cc5a089070d52222c425809d0132023c2f885ef03b2088c32388e3084610943a187450512053c03c87a70f0e1e1400582c50e212d163318661090211c25a0c7590ece240c46f867313c517ce47d8b410b5a16fc04f809d0132016c02c82fd11be2d1c483875912061a943398b450b96238c201864708be088c2f98706968f1aa45714b458e2a23fc2d6867316871e0c4734b418b5a027404c821f03b217c435489070eb21d9448188ef0ce62cfe3938b3b8a6223aa598c8fb16722cc433886730b92240c59d8734967b02dc16e4b3b8a5613ac4734b398c1e184447f850f11c52cc647d85ad0b9623ec2d681ad08062cc459bc8e30822239a59ac337078d2cce46b82fd11bd2cc604f809d0132191c385822308be17ce35381d9084217ca597c2c1066e0b6a516c09f013a1d645164b2d91d623bc595c52d09d52ca63cc8054964f1dcc1f94b25817613b23c1c61b16351e063c1878096470e1419a83f2964319c43864b1f869a1caa58ec0bb05b92c6e20885ca963301e435b87ad104e20ea406c84110192c5e247841e956f138c55b4a5f86ee297a58ac499092a175a589c6c703e6180a587cb0f1623153c3508734961f2a3439a87370aa2297a586ca0508ed2ba621a8ae89617127c03485510d492c2624d841c960f142c4d84b058936107a581c6c70e152c0602c805b013e1a943864aff8c1a008401188650c3e177443a4afd807203aa57dcafb1312187c49a4afb8c22184c4954af982a6057c1f94af78d92136c3854af58a2e169a506c6c714192bce316860295e3156c56c4a9d8266127c54e4aef85760fba576c70d052a1c0a575c1ed04492ba6362860095cf21ec339887295cb09c40344ae387221d12570c3070e352b7e183871895bb1af45034a7394e6216256dc34d14952b661c8874695af006400a81e30c320832562cac510ed2b560e6863b0bb11fde42187f695a71a7c1bc873695930dec1bc8ac895a3073431d8acf8d0a1762551c4a915452b3617e8a8095970bf45354ac98d3a01a2410c84110412a2e00d801715152b1e1ae82e2958b29344394ac38c1a18023d7c2fd05760fb23c7c0790f1e1eba560c6b30e852afe1b4873a957b1a640344abb86e61ce255cc69d0e192ade34c870c956b1a7454e4ab38b5617ba558c5ab0be92abe2bb8aad8dae1d32555c4330c01298e3a78a630ea12aa614e808c954f159c3578748954b158c2c48aa389561d0a550c3010e352a7e3228718953b1a7c0344a9b8c861c5a54cc6a90bf11f1642087c4952f1d1c25b8744952b15bc3a84a9380f204243d387c790861f1a548c36906592a3e19e872a951b1a8c0344a8b8a7e13ca544c633150f0c2c38c4a858ab61d0a541c6c30e9d2a0615d83f494ff142c3bd871688a7142c3b0856f0b4e141c25d871708a610da53ec01b002e13ba53dc50b0ec229e6315871694ef0c0438c4a758a1e1c5a539c019002e287251bc30b0c8a28da538c3ab13cd29763228a5c94df157c3a34a6d86d21cda535c2bb07ed29a619b832094cf1e9c35a807894930c2c5244a658d861d32531c5790d960232530c6970e19297e1ba806894bb0c1438e4a5b8a16289252cc5eb0e21295e17e81cd0441295617e8a5386ba2942526c5ab149929460e682e2949f0aec1104a4d803600642e74a4b8a621caa524c2bb044d291e21285ee8fbf20fc3ef4a458eba1cd2521c2c11483006400b82de947f189438b4a3d8d1a1cda51dc01b002e13bc4334a39860228de3bc8718946b15c42d34a338866181a518c019002a0842403c83f100d28be2d98710945b1b0c3854a21803600545104a2b86e60fda514c50b144f18ac512c7770e2d288e1b987369443111c253844a8fcf1f2c41c87e6943f0b041a182da943b0afc16f4a1b893601a250cc4110b9d285e2d585cc940b12445024a158bba176424e869b00d1284e2ee85d9093a1072504c4c914112846122866e941f07bc3198606941b1b140464a0b8d7619ba504c2a10119281e3af874c940b124c39a4a0387660ec40464a018d921d643a649ff83ce07a44efc9df001527f605784ec93f70ecc2bc875493f302bc16f49f7882213aa4fac1e305e527a600581bb13d127ce334866f04ea124c03449f18f4e27be02a87870f3527b60f882a28f031e0400549eb801627a602a878110821e6234ac7a510822052349c6950d2601a24f3c35d065927961cd874493c70d3439449e1882226124efc0790f0a210c3d349dd8f4e01e24edc1ef0c0d) (ReplayFast.packedGroup 6 0x182410c8c35011a15e43a68add0dba303c2758411169e2562609cb7d0e1a0de415e4c09981e19c4399869d0aaa04dc1748ba3835a173236ec75f0a562de439c8c090dba1c64188837b156a21c4296886c84330b44304875f182a2e8c6168c17001e212445b86370d2e1c6438b873516fa142c09c8b0918260dac2aa8c23092e074410c870c982f30d459b875f14c618245d18c2d186a1d7c60a8b371406305c60985130e722df42958697132e2c9448c4609986a2cdc3af86c317d229e4315874f0af213ec3048aa980662aa25d1cc350ebe1a1c35e8b7d0e9e2e8c1948b0d0cd530de36583b10e9d30d62bb8a0098670ac4365870a986313ec3004c2f80660a740fa4c2d857e308260bc75f182a304c5be86970d0e29e415f8c21182d30a60dc85cc982f25841608c24982b143c54d4c1398261ccc09c8c150ebe2cdc5d186c90d960afc3618335182e019c02f8271185a30a445b8b09184530b604685790ea205540af84530aa930a65308896982f304c39981390a5630545d186cb0d920b4459b837d182e15e4046800f1092229c0e88a5f093622ac61189f7116d308e31b85e0982f1d7c59b86c90d960afc19a8751079a0ebc38c808d0c6e225c53088b698271d7c59b8ba3057e2de434b86dd0e2e144c2858c12982b1d7c59b8ba30d920afc16886450e321c5c185830f0a1e142c60e8c290e661a5c609cc130d7a1b0c60a8c230d86104460b89a7165626ca614c7350e1a04e4136837c983b1b8460e4ba3966e1d7c3a6874f0ade15dc2bc8ba318521c5c28783b5052630ae382870b0d3a139a614c75f166e1d3c3a685770af22e8c2b7862b0c6e190c60f83b505261c243438c27857e30966108c23937a28bc4df4c21981e1c4260fc6f3183b139c5e4c4970e692e8e1d6837506ee0f3c0468849156a01a439a84970e112cde3af809d013e015c5e48b8d16f223cc3388c1d166e1d3c5d1870b11ee183432288d3183e2eac46b4c1f80fa01ec51583b4966f19c447d85ad0ebe2cda60ec75f00ae1ce45bc8671179223cc5c688fb0b5a0da446b8c1d166f1b7459b8716983b2f24479809f013a1d7c5d1870b11ee18343228bab11a5306e0468a03183315e43a84c1796f219c436186bd181e30543088b1a982b0cd458e89109827265c36186bd181e21a45bc8ab506da30465a7895a981f16ac2d689c6981b21043d24c0b85821c42564c8751592252a604cb790e7225144348ac8906721044194c0785820b6a602c75f0e2d300e19a872c98031b343a64bff87360bd25fec6730e4d2fee3bc8a7897f31de45504bf7870a2f025fac11d0b092fce2d986a916e12ee60f18bb897e302ec2794bef8d4e19a22cbc1730b15015e2c6809f0136015c02d85970aaa2f5c2ac4bed857e2fae0dc82de97d31d645324be783722ec25b4c09d01362da25f2c09f013a19c433987070d7623ea5f1c1ef0c052f8601c820c97bf1a9c3a24bdd8c4a180a5edc55f15b12f6623b866c97af1dc42d34bc98d2e027c04e876b0c6e1c325bdc55f0e85165e2c6807d00f6015c02d852b1792165c284850d11ce156447188cf13ee23cc5bd87510d2e2df459288d7171f0dcc5c74bd5839a18a42ee4b7b96f6241a5e9c40309d52dee34b8737066a2c9446b837306d2237c5bd88da97a30e2c3a24a2b813a026c1808a2a979f18e43864bcd8b5a17323d4c7a900f12f2e31185d69793015c02d8554978f1a5c5be4b97813e02743068b96978b1a9c3844bc387361d1a5e0c0cb05e92efe19a8bbd8a561caa5ddc3430e552ee632388d2976f23ec35e8708976b1b0c35e88f70b6623ea5b3c5ab16cd2ece338872697630afc16d4baf85e617c41c28bad8d4e1d3a5d5c1b9142d163602d80570b1a15bc2aa458d80b6015c2c685549753144c5704ba7870a1d1a5d2c1cd04512e8e04f809d0ed62e86315870a973f10cc318850f08c52e76287871c973702ec16f4b998b562dc2530c1b905b5163648388eb0b1a2e642ad852b013e02745cd88d715e2237c15f85210e22119c5ce88f7173e23ec2d688f30c4629825cfcb990d0e1aec3334b9d8b5616cc47988fb0d1a1cdc33383630d4e236c1cd8748973716345cc89070ab6027404d8ad90e8e237c1c2837307e52e6602d80570ab12e5e385870d0d861a5c47b860f11e52e560b9858497270cd43954b91857e0b725c7c36907692e3604f809d0d7a2e2e343870897131a9c3834b878a5616925c2c6a70e852e0e30d8a1897030c1438c4b378be62cdc2e84b7f871629ba5bec7590e6d2dee04f809d07161d141e386a702e61c243b888ee96f31d6439a4b77813a0264306861d0452234a5bac6a90bdd2dce3538b7183c617c25b4c38507360fcc1b188da96c71aa42f84b5785e607fc1e24b51881e172a2f9c5f311a62d4447f81b911ae23ec2d68b5716c6239c33886730b92240c275852b0e760da45a788da96af2d4447f88fb0b5a239c5ab89030ce61e0c471850911de2d6e29f872696af015c42780c711f62d4447f85f311a606e45ad88e7119e235c5b488ef0c3a2d740dc88d7036206dc0d682e911d62d5c2968b5316df102c2754b698a12238c20884eb0a562da439c877306312db63b9873c96d719cc3944b6986e60c625b3c1e30be92d9606780e696b717cc4698b5111fe06e446b81ad11f616b45ad89030ce6239c1718783066a)) (q (ReplayFast.packedGroup 6 0x19e42c184430d6e1d042f682f287d732244728867115232343cc88410f4a0fac3a287430742158c03c43eb90ce2394646879910821e9439382bf191222a435380df1916160403c86b3096a2664224862f01c20fac30148018ece26843be89950ee6267c64482bb11ca219c45488010e8a1d0c1d0856300f21e9c421879b190a251415f8c91191a325c395835300aa0cd424283ed193305942c54c978a861c9402a8c9584be0b6a400c76713421df44ca8773133e0f8c4c08c8905760eec4728867115232144a282bf1916324406f816507da0cd4394872b05ba0b6c2a1858104be01543cc879f108220e43d287d300f205d425a80e30891037e64882bf19161a9c64481fd11ca219c4548aa500f21e9c3d2884310821e6c4008791191a19c464989970c761c1c26785890b161d042a1872508320bd416e80df00751066224844b07f21062649c67d0cfe0152648c545191f0d543954c8d8e521c9c1aa83530a860152645c28d05160bca644c3a3190f15943a34c85915621a41ae8a53132e3214339899b065609140084c85932a316c3934c79816e0d5416e4c55874227c24fcc9f90bc12c8609182dc8f43015441387a094b3167438643e98e0a126438543e3915621a462a8c7907c60c2417e894507d20aec3238c1b13420afc5908c850a12139452c870c990b239c6264b2191ce21a45904c8183120fca52cc6711902296419a83630e52267a52cc8e710d20fcc52c81890bde2af4641c5ab132d32065428c8098f30f8c17e894507d2306c4d082bf0d4e31dc4cc84330c6a180263bc6a70d52266c15d86470e0a1a1463a89968f0b1e140054c4d989a0fca60dc8ab11ce306a1f4c3e307d20f7c63c89970c8231dc3b389a118f71df463d899499030bdc2fb80cb0842141a629c8ab10d210cc6294c778d4e1d9c4d08c7718ff1a9c45588e710d21aa44cd86850cd208f4383824309c2136c034808d18fb04341964c798c8e0f8c17e8945057e1d9c3be89a1132a31e463dcb7b132531e63538c7518ef2aac4cc4c758b561c42639c27f04fa0bca638c243065531be19a80af05b931b61f78c57045131ae421880098d30d8c39b4c6783520caa632c2490655318e298872698c31a9c3aa43e3915621a41f18c55933210cc31a8c5393b600421f5c1d905ed0f8e1f18c530c82294c4a282bf07d631545774c5d83ce16dc2f84c5591ce21a419a836306c20d7c16d899f00d206b420d87290ce217821f5c2bb0c82294c4a282bf07d6239c434877d18aa0cd41b0835f05b62af403481ad0bb7106c2ed43eb8a22010407c80fb015e0fac16f81ad0451314e473886918a60aec32383ef16430cd41b1836106be267c03484e116421ca2626cc4d06591c7e324850f0e3d314e62982bb18b9317e354874298bb1df44ca8773133e239c62a83350e56316e29889928d2b135c34a807898b309141954c55865a31341f64c53932e0f8c434804118aa144402080fb07d631444ce8647044e08a40ec81ad0b5630742108c5298a3192438e43e3819631443208a53128a0afc1f182f703b20aec1f7822118af0cd44fcc1ad05b50f8e3208a53128a0afc06589f912260bdc0ec83e30576089c1f6803702ca03a24fcca53128a19042888041057e0bdc0ec8227044a0fac0d689f901f90f8e19a83e318ad315615d864707de08a4113835d06be06940ea4c51932e31444d085ab1156315462c815301b1316632382bb188e0fb4353833506ba17c43a2894503b20bb462bc2db035a088262ac8ab10d2010415d86470452089c0d2801098a7118420185ce98a322ac473876718371d3c3a885770d96306a627c4e503123112626c151024e063a625c63f0e3131263be84e50e15311e473886907ea0fb43b9833506c20d7c4cf872900d219c42708706988b2af43864c438836175a620c333065604ac4f94abd8d362af261fc2c707360c8a5fac54517ea1caa61ac54f0aa201a2615c52d1843157c5ca4c1f80ca019c1be4c1d8c1e17d2609c2e705c604d40634c0992ca0cf44bc4a139426008c2ee4b3780422cda5c7c5d70bb2008c59bc1c30021182624c84e688a716ac58d42198ebe2cdc10c84530102020c424889b0dba18245c7873916fa1a7c55a81370d2e212400781d305d1182630484531176086444d875f0dba225c0f18c15114e18643a786a70d7a22fc5d7c5b30be1298e1638a03870e0bca36ec6451701114e61a8b370ebe298c61a875f182a2cdc22986cb05261d342b78c2b0c8a1d7c59b8c15186a182410c83851406114c36582930e9a15bc6158c13183e1c24343860d0dba217c49f8ab506f6302439c46dd8ebe2cdc60a8c350c120e1450184530d960a4c3a6856f1856304c60f8709058e1a1c6104453966e30d45018385043218243af8c15011a15e41d7815502be1d342298c1d086e141c28986dd187e2ebc609c637137a258460b8932975f18243af8219187e30d459b808d0af22b7460a87190622304c34b89bd130e26fc4b08933058e078c2d98619175d30fe3228719060a216c4a580110d2e30f60e185d88dbb30d459b808d02be1d7c60a860902aa114c10c86dd0c8a1c641828943128e252461dc9451873104459546dd986a2cdc04685790c12057c3af8c15086e141c289815508a60ebc50183850dba30b64ad8999184724b460bc2c713e91b7659b875f182a) (q (ReplayFast.packedGroup 6 0x6f600c81bc837f00640df41eb805607aa214c02d085110b6016842c885700b421544178036105a20ac01b082900f600a803c8077005401d44d9812e136226bc09709ad00fe00a803e817f005c05f4b8f8c7a2e725c6c76f18d12cde1808ac694571dbc5154609813e182258bc75917192c260118b08960b008c5824437806a10da023c02f008d139e04f84e6818f007c06340c9803e032215ec09d0579063604d818c808700bc0214045805e01120c7c09b031d282601a8a0881b300c406c41f9806607e20fac03303e91076011841c83af00840eb4191813606420fbc03303ed07ee01981fa883f008c20f41d5804207520e9c02103a5074601081d0953f008c58b4a0d8c7e1c721f5c50b0e350f8e0b983c6847b010407d40df81be22ac47383a7075202341f1823d0576283431783eb0e150f7e21a860a847b26641f180df0756268445588e7074e0ea404684a3070a08f44ca84dd153e267459b830905fa244c4a28745057e0aec4cc88e510ce22a435383df18ee1c2c38489810c7619c44cb85ab0b961d1c17982f5080e053406789fe966f22ac47380df074e0ea404684dd05760eac4d08385166e1d1447388690d4e1aa43848c6d13352cde1b0818907ed2a7e1858a9e953b1a1c39b4a53830a0fda11ec0df075626841c2823c8f37132c25e870a8f331c1425f870c87c7037c1d589a1070a1df44ca823d8f321d1a06fc2bb0f362604529899907c6037c30688ab11ce21a411e8a9d133a186c4cb86c5141a2cdc17e8945057e2e3c19a836106be0b6c55e8069035a1c3424a85e0971f239c43483f302f6060c55e870d162a139a59bc3e30f362604529899901be2a744ce861b132e239c4558a0d047a183443483f502fe011459b8228953b08f43cd898114a62a244cc4a5381be1854308899d132e0c2c3bc8c4a93f310cc284845a8f37037c3068c530f351e9e1d087448f4b010407e479b81be1834473886913321e6c3d2836106be01a43d3899d0c1e0aec2708c45132d1e9e185871e8f4b1e6c4cc80df0c1a239c43487a5133a183c15d899707e6313c1f7830918991e961858aee8f37037c3bc899d1332183c4cb83e30dbe18344558b8e87c7037c30688e710d208f41f189810f362664544899d0c36265c15d87050e162af41b083f303122ba4304479b81be183447388690c2a18444ce899705761c141858abd06c20fba1f1c2bb07c60d7c473886906c201a411e80df0c1a0fa21f1c2bb047a037c30683e2847b1d9c4d0823d18f51e662af8992847b0aec11e43e5824e0fc211ec23d0d4e037c30688e710d20f941b0835f07d201a21f2c23d0d4e037c30688e710d20fbc1f9830b133a0f944c086150c3626644cb83e90e0a1c2c55e818909ce0fae25d860087cb037c30686a7047a0f8e1f7830911ce312462643df8d4e18344cc86a90c1e1c144cd8685132d08f635380df0c1a239c43482bb0ef2267411e833506ba0d841ef83e506be251403482bf07c6260430d8997157a1c1c24a89f887c71a9c623423d8ece26843b9899f0ef226743be899505761a9c06f860d11ca219c45488e7047a10e430d899707c60bf44a282bf1912322c1ee83eb13350f7664886af00f21e9c421879b07ba32321f5c6850cce1c1c25c848d09cd0f8e06f8779133a08f430d89970efa265430a876713421dcc4cf82bb11ca219c45483ed14a605944a282bf192232245528c8b00f21e9c3d68843104e1e6c41d8c8d0d6e0f7633d867900a908f64c086a701be1834455886907ba08f44cc43dd8ece26843bc899d0576037c306860f18fe265a11ec60318ce004206fc79911ce21a415d8a9d01be0aec1f18981181a0c2448982fd128a1e943cc88e710d21d0c2ad83eb132a08f419a836107ba0d7c39580690a5627b627185a4847b0f8c4c087a5181a0c2448982fd128a0aec1f58995057e1e6445588e710d20fcc0c48183190a27b44cc88e710d208f4517899a990b0afc45588e7190a266c5068a2f1331321636086bf0119037e15d879911ce21a406f8a9d933e0d8c1f984ab8e6e2a7439c40df8d4e0aec1f18981181a0c2448982fd128a1e943cc88e710d2037c19a836106be1ca4034867109561c24271899481bf1a9c15d8c0d05fa25143d2879907c6260445588e710d20fcc0b280df132a06240c189ed13321aa411e899a93db18bc38583e90e0a1374034808d04d227b211ecc6d0e120cac271823d00d131b6344868b00d130363cc83e31156239c4348c0d132a0aec1f783f5066a0d741b1836106be062c4a2899f00d2011415f84e30e520b6c6368671035a18ec3178709043e265c4cc86a703b2170c2f84c5582461caa60dc435099930363d2879907c6260447288671152239c43482bb07de0fd419a835d06c60d841af8165128a267c03482bf01be0b6c394847d04be32246488745154a3152400cc0d00f11e964d08c1b0f330f8c4c082bb0ece1dcc3be89a1133e2654400830905fa244c4a283eb87d612ae64882bf191207f44728867115212ac3a287430742158c03c87a710861e6c3eb8c93192e1cac1a98055090a12242c5844b01c2038c17b82df032a06fa255c2bf1912037c3cc8563095612d42c184490e4a038c16e4799857e322c35386711922239443388a900f21e9c3d68843104e1e6c41d8c93192e265c395863b06a61c1c02a84cf0912) (ReplayFast.packedGroup 6 0x346e05e82dc9a33055c1f94d178072083a68ac6610902198a689c685194d344626a8cd38072112a653c6230bb1315e0dc85d295270a1c549465b8d261cda18fcc5712aa25144a48859113223544a98947194e252c4a28949128e14b42af85230a421d1c3a1831f0d4e1c44669865b129d329e296855f0a461d1c081839d063e329a684c94919e6251a662c411128532be40a84d698af32bc4dc8995134626ec6848cc509da268c2b48567132a24c468389b1016a315a687c5b50b6e277a686c5690ace33ac6864c5791da21bc45882c10e2213ac20183fd1a1a26d43468a3d18ae177a686c5bb0f0a34344ee4cc5932a268c4988d09067e23b443788b113760b0468782dd06823312687c995134624c4684833f11da21bc45889bb017a331627585230a421d1c3a1810308fe12c46624d0992620cfc476886f116226ec29585330a6e27bc68485670ad232ec4ee89b51a1b0e74685c6b10e89342647688b113761d1c3a18cbb073e0e744da86af13b9341e476886f11620b040dc8711067e0b7c2d785b1017a02d43c08b291a0b14cc6554d038d76180267ec6970bb132ee3438734995f0b0465d88871192241449e89d9134226bc2968711164a13b4275833f017a02d41fe8cfd0ac232bc4e28d03165e301c19a8a3d13a616ec3c587810fa62ca40ba84830b15340e20181ad0d2e177a67ec3fd0a42160c23f84a5165220343c085bb08e533de592892299770b0467b8bc30abe15942b1899310d622b447489ad1976269467e89dd0f5220043e68711067e340459284eb09da0ff405e80b513de1e24241819b0b162cbc0ba4d018a8214f44f7433f85820cfa67fc5130e3533f61ce87450d4e1ac466989a899f706e45cd4cf98a7a338267bc2c1127624b4497855f0e861a9c67b893319a624dc51789350c462aac5748b1519b533de2af8747073a0e7c44a885511a2329a67ac68300aa20c2679c55f178533c647a88b913e133be310898699db1aa44f24ceb8b721c42674c1750b15339e0f081dd13bd33960b8858499c706b45974ce189aa160a66fc38b0e8d33762ee85d704e6074266dc6970e052c5658a84e6867f0cfc66cc1b505b5335e267858299a71a3433387350e6e28146694cd587363282669c1390aa9334605d8ccf8a5a13b2666c6370bb1332e186872099931ed43e44cc7899e1a9c3814cc5873a27c2661c62b0e31330608289ea907720ec35b4cbf8c621c5a65ec09701261622475c8eb001e202265dc86b115a23a44978caf837232ba005c4170016200a65cc5ab0b5a269c36689a8996f0c3438d4ca99952041a65ac7350e720ddc3494cb38f7e1ea2658c1750f1a1f4a657c2c10e220b7c60385af0b6202f405a833f0f022ca4656c53d1957104c2754ca98f8e2772653c52d0e2213b429185210b5e16c42c180a3094a277a652c585154a14f44f84ca3866e22ca650c2c705e508e611c866a993f26dc29889aa993b12f4263846299370e1c19e83c4988309146204c9782ba043a649c039042132364dd8531135d32164e2861d127931fe14d829f035531ee1228c6d0cd131de316860096c716cc5b14c53936a14c44d44c479786311a626cc4d189f274c33989c4989b274c62289c4988f2b644ab4c458b5a172a5b3c0870af52c3e4e2893d16ce2732023c099008d29364d88531134922de45b87270e520d0c4a48531128d232e1318668918f2024298887c918700d4019860a914f069c45348bf8372287a45dc2e705ca09c40e948b7913e1c9a459c2c114c122be31e871c9157199c134866e914f09940e848a3858e0e1c4fa489f92be14c44ae489b836e285a44bc775161d224e3078a4c802321a4008488d90c6227a442c885113521f6438889690db2204449484991122232422c87d1089210e43288429083216c420483f90a620fa41cc879107120ae43a882a904f215c413480f90be203a404c86d10110236427808c8ffb21343fe402f803a00ba012c84700491fc600987f0808f00740234043803a010a022c01d008900f6048803c8077024401d403f812200fa01ec027007900ee013803a807f009c01f408d90920232007c00f011900464558010913f228c008489b918e004244bc8b30021224e4618010911b232c0084845917e0042421c8a70021210644d8010907f224c008483991760042415c8b70021209e44b8010901f227c0084809915e00423fec88d0021020e0418010810302040084035806a0042019c033002100be0178010804b009400847f1908a0042042c085002100c6018801080ab1ff402a400b8ffa002a3eac7fd0fa91ee63fe87b880f3209c03c47c3904e1f0a3cfc8390f3d1e3641c878c8f1720e43c547e5907220223f1c8390fe11e5e41c87968f1320fc3c447d9907e1f623dfc83f0f7d1ed641f87b48f2b20fc3ca47d79086203a3ddc8430fc91ece42187d68f5b210c3d947ab90821f8a3d1c8410f7516f641585bc80f31eb403c479f8f5601e202ac7a300a91e763ce80548f1b1e7c02a400b8f1a002a3c5c78b00151e263c4800a983b16b438844538c22114a4ffc02b13fd12ae04d84aa981b16ac60e4ac98d2e2b22580c09d16012a662d98a98950f18fc5434bab8c262eaa5cbc759172d035601480d4855b025415642ab812a0aaa0bac09302e905e6049817882ef024c0bb40c1802e0302061c0170185)))) (q (q (ReplayFast.packedGroup 6 0x2b1a6fcc7631a4537de3b48a9482b3056406c4df5896637ce0a789dc9be30bd414482f69bdf02c416282dc9bdb003c01840fd831603f26f5c567158137a635d86029bcf025c048844b11c1379634b87349bc7159c3a14de189c616a26efc7710e7137760cd81be9bb702ec0734dd9816a1e226ebc3210ca61d126eac5510e71374e3bd8dc19b821a346e6c0570e6932d665a85511b9937460dc820c9b9f02ec57e4dc98136027c02b85a4951b1a845464dc19b821a3401080230bbd16366e4809b013e16342d44dcd996a196c1ba8c349b970b0405a81050159372604d809f0b4d371e108820d04fa0ab26e2c0551035370e2948521020a040429989ea9b8328f41bb88969b7f060c1f948258f3e2774412856b13de36f62068dbb8a6613aa6dccaa3096611226dbc62b0e3936d62a28db3868e1caa684cbf519c22ca218fc31f1a1136c6140828b041d36be12f87289b5b0d143944dab8cf61ca26d4c2cf0645369e0b983c8850f0b1c17a8cb30142029c14384ec9b4b16dc0ee85f09b0f0e2c1f1431f85b2361c18f458782ca161a6cfc7950f392d5e2dc8788863f0b6449e89d905820c7c3b9897f066e2cbc1c38b569a3b028406a42d9863e0b6468e89310ed626e43bc897306861ca43388ca3143e26c40d68ccc9b0b0d0c6b1c2c1163922be28d88ae9a3b34746c28d631a39366607c80fb025e064268ec2d9063e1dac4628901133e1de44be838b066e337c2af85631a3a2a4c4f24d978a261c726cac03919a61124202842c9b072cf419f89ee9a731a142eb48b78f6a030216cc2d91a7224c445b8d829a730b646ca889510aa23441cd8747152e15946488d389b2b358c16c4d538bbe229c3364cfd8c4633f269bc9cf0b5a270269ac039088d341e0ba879f0fa5329631080391b2516f61cd8c1686830b041a042d9863e0b644dc8ca50b7a1d1a652c995126223b443788b10582268c2b385691a0e26c468e833f194a14cc28e89ef1b2a277469b87449a1b189c5554ca591da21bc45882c11a621c442758d0d080626d434685df035a229c603866d0cd2119c3538527063a1d12549c2c105ba0c8c19080b502922a4a2dec38b0ee625ca16cc31f05b21d1c1c58d990e8e0e2c6528d970b7a367a16cc55f115a23a449789ad132626ac16c8d3507161dcc4b845bd8a8214f405d8747073a0e7c3a182c1067e290c16f8cbd037206bc6a987a115821abc2de434186822c82143c3270646094c1438d0113b9368e24589ee9a87108422442d98ac615946a9839d05b134d65218d431a6936666cc893a9b3f1d1c1ce839f1b3d36860d782de9b3f35046958d529b3b1a342ef4b3d85820d0459e42d98176158c2b282c11aa601c416c82de9aa702ec160833f14860b7c0d78d531b3700a401380e69b331dcc4944ca58e8e0e2c6528d979b32267a652ccbd0e8e0e2c1ce839f067e34745218d97194936663b9896e9a83025c049858a9a6b34d46a04d97918a1dcc450431f863e3426684895484ab0d143948255064136561cf839d13b9364e55184b50891364633f889a97ff0b1c5ff4d8f8e8e0e741cf872b0e4e160c69583451b1b12144f84d8b891a139a6c4c33d07c535fe46b800f108133a669588011ad61f342428ce8863f0c7c6bf8d87991a2eea62dc53f18b535fe18f8d7f126236166be892e9aff0c7c6bf839b1b07268c6b4c34305822eec6b3c3230a3a1d1a45bc343180e06bc16082dd067e22cc4d188ed10de22c418d88b71776122c29d87a10fd220bc6b48d6719d61a026c0c535177535fe18f8d63873635f443588e91ac535f62988bba9af7051405381089af316ac30985ce9ad3028c1928711050a35a26bbc54b0f1a207a6bac00f104d34e61a18bbb0e52150c1608c0706421d1412f8d389ae7003c4364d6385820d0c5dd8c9106461d1c2a185651ac533862a18ce09ad727bc6b589dc9ae30ae43864d6f8d5227226b6c4d30b1135ae2b18d2b1546150c65885889ad3195c11a4d67980e0cfc6b2c1af13d5358e160833f05ba1e3405187cb0211358632e82349abf19fc33e89ea9a57158c6954d51900235444ee4d5d8b5a253a6adc6a713c9356605c80ea9aaf10442234d558c5a2aaa6a9c80113ba340427680b90166354659484090f09353e2d885af0f09353635489b49a971e3c414856a9a9334045924d478b02112a6a2c1a9048d350e16c8b2e9a6b0cfc68e81af05b234d41cf839d0e823292696c33707c5329669681751949350616082df017602d419f8d1d14821d143a385650ac63504699880113ba1e443e687eb16521f1c68081750212162c19384d5033a00f415682089a830a04143828b04120c9c10581090c421f243ca803c9a7f024404a82109a7b0a04145820a9a730a1c4f845bd8e2213bc1fe85bc85b31d1c2b185650e8a34740d78019058234e40da81af03720064160853d1a021e844ee87110d621ad414385bd07fa0c8416c84ee9a7334c469c84eb1a770ff43884d398f161e243e587a9021234de14383269a6b34743a187450aca158c1ce8d3390021ea44ee8b291a0210243c48d31816a13b2204c40909d532ce17a8c8b19660352697c4eb0806177a696c7cd0f9e20046808d2b9546160a694c4110ba532fe2878cbe8fcf04243f382349a4f02ec692c41109e5348e1868cfe9a43143c2324d1f8c6e1c6268ec2c10682) (ReplayFast.packedGroup 6 0x3a3419a8dde9d271d1c54b8d4a9d1b0afc0068b1d00213a0e59288689b1b12fc0464287801a0a1c168805301b60c5415f8863003a00840b98d8d05e60f240ec82a5043e209c1018e8301d536360068d8d110a014c4318385072222247468b951d23156c747c7590ea13a3600688690a5a20226c6c05310c605cc2be82bf069a31e416d83e316620e341c78ab302e621344238013172a1cbc2c584a91b190a1e15f805310c600341438e8b910a00446afc34d16392ace00688c6850f357c28788651d160a1c43888690176014c43183e3066a1dac39c87370a561a5c5594d5f8ed6014c06d82d10e36357c38b4e8b80a6218c02e800d070a0e1c1c8880f11121d5c3a787510aee15e464bcc97011a0a6c1994dd38d7a09226afc64506210a1e43482870a5602ec15f805310c60b740068335069a22143b68738850f014c431800d050e2214420c34d0def0afc58e42878a16036c02982d10eda359c38d871701760c4431f864910ea34944324053801a0084143805311022cdc42082bf0dee22146e98287001a1bdc442836300a622043b7873900ba01842aa4ab39a4a21d237bc00d00220034010805311022acc43a8023003a357c421863d0a1e178423286f70e2d38ae2af88089abf10e4010863714252fb63bc8d2295670034010828700a6220459b884117da214c186851b10ca357c55988569abf104415f884d108e004c0dc861f14322fac62b85b10b5e02f405a8d5e8a370c3428d8e298ef2190c3904bed801a0084143805311022cdc420881d10ae0c2c559c6451c51207605d8bec80a70a1c00f802100a6216c1ae82e880a70a1c7158889001a2acc4138053103a21d2744c6af100120760118021103a21e4577c6230bb920762a68023001a00840f18b63108a1a142ef454d8046008430685dc80a70c6c0068aef110a0d8c744881d0fea1f3400688850372187415f83bb05be0b6c090835900a6096413082111852315c34885af108a3a0474588711d1a324c208844102ea162c2c4855f0a993a363ff8791007a02ec20a4e8b8eea2a72744c00d03720afc423801305be3a2461485b10b5e1e0405a80109d1300344428e878ce23a163b987369d0702ec0084e8187460bd473fc14d0e8d39f633e8c571c9b121c3934aef95de393273dc0a3020d393615f87270b82359a577c1b9057e187416d800d0e4a39340084ab395de2acc0068e7990d214d44044e5d8746034417a4ab395de38ac44482bb1cba21c43be8ab29cbb0afc426884700261cac3938c91191234ac1a986711cee21d433e8e5c95672acc43a8bb31ced2ace15f800d0e561c9c70283550ce219f4339884515661c143178c75107139de01180210c761782577c287001a22141b18aef107e1dcc43480bb10d2399439c4e6d8abe1d1c291838501fe0cb2735c3591c4b1e343fc4aef86120a1c1b1801d001a008415d8e291526087c31783a703f52a4e3b98aee850f38ac42f8a931c4a214c4448d67050e21c40c5839b058e007c00e82f50196143407a4287873621344238013073e1d1454b82869c4b00340088889001a2214735884107360b1c011802101760bcc73688750d2e329c2f088390c763892736c2df03b2007401081b910ae0aec111864716b221926e9c50b0e2200343b78e6d108a374c43a85ab14f221e2736c5ad0b6621d451f88789acf00340084a9390be39b47158a9310b622241cd82c7109a211c3a28bc3152e0bd41798c8b029a01e43f482c70736095400f800d00420b9c17482fd066a209c394832103b6375c11a4a938afa22241a1839b058e213442380130e522eec12a874517862a5c6b3834109162a4c6bb40fd8a3203f2736c85f001a21c473688411afa2022736ce2b1112217c1cd82c7109a211c00f801300420ba419a872b1b6a09541908c89152e0bcc2a18b2905062002715ce771c561d9c736874e9cef39b473ac7670e9939ce3c687f906ad39c62ba87509cdf2e4c1744e6d9c7615e41d787670ea139ae00f80211cd30dcc1744e6786ba0caa1cfc39f190d399629584ec9cc70d0c3944e6198e60aaa72fc1bb06920b6a72ec9ef1cb7277472cc3a119161d12559c84d001a004c35386bb0e8a1d0c41c83a11c02183c5594e57848619a272ac8891ca71a9c5714c19875e3062728c5c10e4d393e2e284ee9c9b315c0dc84e989d20b7a722c61d1c89392e35d8d548b831c442e084ea9c930b7c2e484f29c8f135c0b7858a9c8b06e45e64e438e522212714c01d004238a2614c61d1851390600f801d030238fe0af80f29c7b05941e34e3b8d961b240464e398a1638de3bd8aa09c6b180430386c703e938ce2d785b10f0138c60dc8d789c5f144c187871a9c5b078c1054e2b8af215dc1d6808c9c530aec1144e278d0e199a712c1e3104d388e14689f09c43104c20589ea82af055c0c84e1f8cfe0d3c397469183762f32347c6910d1e01a270ec06500c61a9270dc33505d1386632184649c2f0de41bd806894371cdc39a837906f6286a572c7370e6a176409c8ae49c2b13942314e13825a0cc2708c97f070e25aa707c32d04ce0cca119c283033a08ca706c1cd0bb1382e2e68e098e1e0b6a703c157031921f6477800f10f927a60d989e89c0b0d4c33f87289c0716c416187109c0300b44f78df49bff1c4417a82f30b6a033c06889fe9bfb0d0c16e4dfb85fe)) (q (ReplayFast.packedGroup 6 0x218c216800d00be21b444483c50c36081c253827d003a160420785d30b9606540ff85ab03d60aac3ef87ee803b003402f886d1112081c25381d90c36014c431842d078a0a9400e802104ae0aa450b885710f218bc111458180a6218c216800d00be21b444483c5040e129c13e861b078e21340098aff023e27bc3f682ab10d207fc69444a7801a10b402e885b1942203c39487e4840f003402f886d0c36014c431842d11120f1c1e2805d109a211c009825b15fe047c245879d16521f642c082f905e604fc38782cb05921e2420385cf037a081c153844b088e129c4004581909a2bfc245801300a6218c216800d00be21b444483c504b60f1c08f89ef102e1fb430d827d055621a410184110896111c2c08b8b894e136257fc00d13ee0042559c00d085a017442d8ca1101e1cac3f2c7e51109222602e885b003e008470d488182e62e54432c58b0952135a429c40513d510b602e885b003e008470d800d00a6218c02e885b070e203c3f28885072222243958ab30eca325a02fc05f1112014c4318391001a017442d801f00420b9c183883f05d20cd4216819080bf064400f802100ba216c173871500a6218c02f800d10a60e141c3880f0e9e30dc3a88e3b0d7a092442fc15d0665214e006805d10b6007c01082e7060e20fc17483350322014c431842d8a160f8c4384191801a017442d8191058e203c3f288851cf210b23f2c01f0042147e1b482e8885b017442d801f004239ba0c8c05d10b6014c431801f001a00842168387101e147c174833506d20644442451f80a6218c216839111121d94216805310c60e4444483851529147629a872a8a031dac53c442d85ea0bcc065805d10b6014c431884d108e007c00e800d002600841748335078e0f140b280f5107e0374434842d110a0da442f84ed09de20243888323064206841fe851d0a3e093c6e1442d801a0a1e40481578a6a13b20a8c34919b102361a482db00c3095c1e2405d80a6218c02e885f070e0cdc59a81651acd0176006805310c60234438806110d2021c168805f00ba14040ad815d02a220242968157072222243a88755050e1d641c1428780be00346e9832a82af0a1c42981570a26014c046806101ae21a443188711a620b4400f801d01e60c4c0fe82bf1a361444432813b05ea10b4179450180c221a43f283b30a022222216cb8b069210b23f2c06105a2014c431805f00ba0cb419a83830fca0e4444485791d1d1f960298287011a01844348863057e21c416e80b505b604ec426801311020bd41e2816501aa095c5c58d010f79055e029828710a6023403080d7010e218c02e801f003a003407a816502ae05540a887e511121d5459a880f00be00346e983329103014c431800d078e2cd419a8e8a8fcb014c0468871001a20245ed886280c3003403080108a03014c28088628eaf18bc301406180a6218c03088890a030e440468871050e0afc42688470026140464487470e8a2a5c2bf8c8b078e27741a48d008a030afc42688471a6232243a28a9719650646559872a80c30a1c4298053011a01740c88061003e007427a850101e9018657f8053011a01740c880611c820cd45e087e511021d5c2aa87388fcb014c431834b06920a1c4298869011a21c415f82d1003e007400687130fca0f0c17a82f3019603d40798511062621940fe88090a5a34c42c2856108591f96389808d10e20a1c42982bf00a6218c168884d003e007400982f505e60f24065816b01ea03cc288831310ca07f42168005016a34c427782df0a7a10443ce87978fb206fa216c84d108e004c06a87bd0f8234044f787970fca135467c840d081200ec3c2844503ce12cc2164e4195fe014c046805d0322359c1c28e8e9c7b12cc2f74d67811a21c414382bf00a6218c426801305ea21a416d82dd078e0f145c58257014205ac68087bd01a92e2e046887100a6218c1e3816b078a0a1c42982bf05a2007c00e80cb01ea03cc28985110626219443481fd1a6203543de82db05e61ecc12b819513ee06fa57fc053011a21c4431800d110a21a4078c53f163d023602f805d05a2014c046838315fe22242b7828710a62e2c0788bc180a6218c02f800d070a0e1c407832b1d1a1d525c5c50d003e00740c080d701e903c615f805310c600340468885050e214c5e0834d0a1a007c00e80f095ff014c431800d011a22141a6828710a6143415f801f003a0e4417a80cb01e338f407a408d81e22224046855b00a62b64431408d8ee2014c43180f111120e4415f8bc11c8203c4444828710a6359c006850d003e007407a80f90a0e06042108e55011a10d425d842f1072167c295886500a6017c0068e97104e0af457f81e30bee1aa45c588449d2f13ac20888750c76336a72ac0f11112014c4318391050e214c28682bf05a209e472a831303fa213442387110e8a2a5c1798e810bd21ea40d087df03d539560458c1514f210da720c05310c603c472a4d8d85420eda078c28710a614342b7875b0e9a1d441508e411d2e03c406b8d8d0b4d3a5e286884f003e007407a850703022822720c28710a6390471d4c9780a6218c02e800d070a0e1c3a8874f101e15cc2ba8c969d2b0d341e24d65836a359268dc34b1a352cd61c38b349d1b0a6c04686d304913a2e196880e9d0718cc38e4287801a014c43182bf1d160a1c4388e830a56) (q (ReplayFast.packedGroup 6 0x1ec03f83850e8e157c4754efd9d9e240c2c688ef11b60e7c4f28bc30ac60e6c163858d11de14fc445808f10961c9c6da8255191619f44f84ecf9dea237c02b8ece945728ac4734b1b9a460362544c779182928ae2c688ef163623dc51589031dfa2d6a515cb1b11ee3bd446f807d00f601fc3b78a2b151235fc469862b0e320c347844b1b96363bd446f807d00f601fc3bc8f0706020c2c1868d7f11a63c2640e88ce9e0f027404d8af107e92c6e2d58ef511be027c04e86a70ef21c2438586710c1a190c58d88e29e0b096c13083ca9e07122c242858a9e0309641554d6d8ac635b2779cef303a93bfe2d585f09dfb18ac5f24efb8ce616b45b585cd066a06b41714ef98b563bde3098b709deb01f403d858d11de01fc5ed88ea9de7027404c8229034a089a778c229044e06940ea4eef823e0f1a5c8c34d1721373657e82aa8b1b239c6e6850d0b192bc61c287448b1b2bc446f877d0b192bc66e6850d15e13bb61a88eeb8a921caa6e4c547081a13aa578cdc9120e027c04d805715e216826e4c7651b912e8604f809d0d862e82774c6250e313b9e72884169dcb071c1744e9f8726388e35a87449b9b388c4798dcd1206222c047807d00f6212c03f8ee50ab615bc48388eb0a6a13b4275874308163a7a772c0571b9a240c04f809b00fa01ec03f85a10a12238c20888eb1dc714d42754ee18b5e16c45a984ee9c47233c02b8dcd1206222c04f809b011e01f403d884b00fe3b8428485a10ab615bc48388eb0a6a13b405c84eb0a3a1c9c29185210e861d1c23f8e229dc3238c467807b00fa01fc77088eb1b9a240c29a84ed0176235c275851d0e4e100c206840504c2175c2ef8b530c1a06b40e688d3007208340d0819f0e21388e13081470962388a770c6711b9a240c76fc07d00f601fc393853511d53b7619e87289db7031c1744ed9869e0f126e6c7711b993ae60d68a169b9b3ae447f8dcd0ce2163476c88f30a12239c47184110c36174c34385f29db31a5c6e64ed7858e2d7a76ac0bb09dd2ee6232845d08422ee42fa4ed382d21612768c67116f13b3e3b98aba9d9b096c1e24ecb82ce0f1a764c2bf1afd37f61608dfc9d8f151c762c67d0e4d31561aa8c5505c13b0e33985cc9d83148432887429b8b371426b4ebf902e135a75ec5350e4d2ede04f809d0ce219cc5db4ebb8d7a23ea75cc50b0b1937262b78dc89b430b0c6d04eb798ce29540fa4eb58ce21c1a759c2bb0e093ac64b58bf312c93aa6122866c85cf0b9c17181351d513abe1718ead86ca0d9c0344eab85ce0b8c2ec85dd026a1274754c27500d13a9e298855f0a493a96182830700853a8e24f813900d13a86362856d09993a7e29085230e8e12c40a380a3022a0a343cf87a913ba1f2c3c48d4f020e0b3616687108d2b157c5bd84eb0826104429187471a56160c0a3828d0d2932a674e8551186a2ad41b58736823314a42908147023232a274ec7390e6a0db455a4e9b8d260dec39c4e998c5e07c43014b518cfa2d4274bcce10b061614269811d13e13a361d787509d171d7473cc6d91cef0eb43a74e6f8ee6395615d870c9c871cac720c57f078d38ee3a28a97003e0a044ee4a0392fa280c4b44e1b8c5e07d270bc4e50efa16a26f9c01b0032174a6f6c05f05921e226e9c05510621a026e1c5c31c1120fe467800f107d359e15f82f2943705c42a0858488b31164584400d801a286a6a4c00d1c2d34a60068dec951b0034546468f801a1a3a32dc00d0cb52b960068ae498f7003463d4c41801a3102041c00d010502060068080806300340184085801a0212019c00d006500d600680349187003446144ab801a12aa55ec00d157930d60068c3498db00346364c13801a304a585c00d16152ad60068ab4912f003444b4a5f801a297a50ac00d142901a6006806893e700344f94693801a1a4a423c0bb02e6211c0758d490f2600fa67cc48f08ed339e132824697830dcc3b98bc10d3e1cda5e0c77306e61ce40068bc105fa223c3b983730e6e2ad434b813719b3074c1744cb58266063a64bc12d021d2f06447877306e61cdc0068ab505ca04dc39c44a9895237ca5c5c2e505d20c140e94889801a222257fc327033a07aa564c75b0e6927a6209840b13d121d62d5887910ea2acc5644875942e226c43a4ac999ce2774105825b13dd2ace0f08d3d0be122263ba8cb490f306dc43ac1b113d52136321884c90e302ec216486d8c8a1c82434c6d11cad1fbe0ec87ee90c71b343a7485b902e215e01c8cd31716111a427c6e10b4910b630f842c909b145438b4847869206ec17047ef855206dc10547e5882234d2011c03900451bfe1a885818a761caa2a6c5690e8d02de1aa80b705c1129e1f886ff07d910b60dc8beb0e1e286213ec6a90e89081e15287068323101c2d785ce80bb1374381405395461362011c423088d00861ca89f0803f05040a18746803b02ec0ab4013851209f41e2400d909e007c006802100ba216c00e887505d20cd400988571cee19c45648e4280270034011883900ba216c00f8021003a21d41748335085a014c431884d108e004c2a683c5078e0aa415381e305e61c3c17c85f50be204fc55984a7096a047c24589f08047007443a802300422bba00ec00d085a014c4318889078e0074421819100a6218c00685110a1220fc0b9887080bf0b2c388401d80a6) (ReplayFast.packedGroup 6 0x23be0e38c1291bf02bc27948d78722234e0f18d66911f0cd45d8488b82d62d02425c3731d09052e2af809d8a62160a02dc2db05c20b14060405780ae10e402d841c81372dec475408f89ee1c5a02bc057007623cc47d85d680af23ec01d88f300ae235c2ef81c7111d015e473803b11e618dc31188f70c1a18ec46981e3057e0bdc179814b070a015c2c688ef013a237c4f389030a7e023c3b388ff0e9d023e2c688ef120628b446f838505a2222c04d808f1096241c1d08c910e560cd413084a719d2036c18b49e791f629143b98b69120d23ee01d88f30ce21a5c47d409d807623cc306862311ee18ec46981e3057e0bcc1c28b4b120e23fc3a786f1013923fe3538bb50be102762c688ef013e027438487591206316c58f48fb945a240a467c637147117ce31b8c04874b0c1c6cb416f8ac62b02079c3911acd01fe311860280fb06940fa407b8ef2332a01dc0f3120e00ec3af85f300fe01f403d816f1afe23ec57f803b0c8a234c0798907074a2eac47b416f807605bc5d488ce91f72c0401d45f380ae19c42f98b5313cd17ce01d80f30ebe241a01dc0f3120e17cc3ac803a91b7069c0e940599c4a0d6a01dc03b120623fc59d85f301e6241c3b388df145a19cc47d8b17167e1b9437886690b7e01643958a8f066a236c1228cd8967f163447780af11ce14fc27648ff82de233c01d8903162e23fc3178647060623dc47185ab16761cac19a88e7143210440d684f3015e0baa01dc90300fa01ec03f8d7f162e28b407989070be61d9c46f834d167e06e4469864711c6172447f867d0cfe05bc2c688ef011e212c3958c910f4227bc3f98793166600ec6a34b3f8cfa19fc0b7858d11de023c4258c5505b60b84395878d058a14fc3db80c0967309143344b17945a03cc483809f013a19c43398ebb0e0d23fe47f80f3120e16fc306860f0c3623dc4718b390866340a2f9c8ff01e6241c2f9860d172e2bfa2f9c5f312062d4c516c58d167e23ba2f9c8ff0be623dc0798907145a18b4471809d013e1b0c3848671162e23ec2d68b428be703cc4838b1711f616b402b809f01322db447187350ce2172c2e684030be62ee25b6c0f3120e2c5c47d85ad00ae1cd43388b4296a703cc5db89069677163459d88ee969b0e1c6c44b3d869a2ec2599c3c7079609fc1554b278d7a1d9c579c3ab0e9d226e3078a1682df015c2c688ef11ce03cc4838af302de23dc2d58b0111fe183c58b88fb16ba027c04c8b2711c62ccc50b85cb0be6100c205846508ba191c21088d30bea2eac44d81b10402235c5a980eb14562d32599c0f31da2241a593c8e701e6241c579816f11ee16ac58088ff1da21e0a580c0f30432241a579caf312052bfe07989070b7e027c04e870b0d7a2c02579c8e70b1a23bc29f80f3120e023c4258edf0cfe19f45db876711be3bb44f7881713ee2202515c75d157505be0b788e30c5a05bc47180f3120e1b0c55547fb857e0bda3d7c34f0e5105be0b780f3120e1d6448188e70b1a23bc203c53f13ed05be0798907074a23fc36184070b1a23bc0b7809f013a1c2c384862f0ce2234c01c820d036e239c3c184111a223b82203c0f3120e186c47f83a58ebe2e820b7c0f3120e07640b7860d0d86180a0b7c58d11de1ebc47181d91456182c30184210c5e234c0ed81df0072112422384d309aa101c1d2816f01d10e96445808f1096034406789de82df1634477803901e6222c047884b02e605a40b789dd00f227bc3c287fb036e033c1658c9301ce0bd412c824f01460c941d24aa58b6206542e64a2b81e61b0c48349e78e6a240a3d7c0f3120e07641eac6c315e503ce03e807b00fe1ebc6bf80f313ce233c15f8b7701e628ac47f861b11c6183c47b860d013e026455584330d7617cc23140f380fe01f403d87af1afe0f5446981b901e6233c5bb807f00fa01ec3d78ec88fbf0d8c5b643d587aa01fc03e807b0f5e35fc1608c750b1a23bc1ea8aa501e6233c03f807d00f61ebc6bf8b3d073e0b040fe888b011e0e6c5e189e505ea32842af8c8b13ba1ea43e387df1af62bfa552c58d11de158c5e143d581e6233c2c688ef1dea237c04e809b11b60f544818b270ac62a5c5528ac10e860e1447b86a70c5e2f94394833515560fb430188e303b2364c0708b32964f01fc03e807b0f5e35fc2c688ef01e6233c1ea89031c0a3244047884b173219f44f78b2697ef1ad43a282891dfd2c9e445808f164d2e662c688ef1922222c047884b0e4e150c4f78b27857e397472d43d58f5e03cc4678ef511be027404d836317322c9c02b8ef511be0f5439c4b9980fe01f403d8d7f06c60afc04e809b01320fb41c282f303b2087c0d68b779736239a079cef511be01fc03e807b0f5e35fc15f88e701b61634477888b011e212c64480f30612234c0dc82df017a02d43888d4f0f7a1f3c06a81751be22a944ee40f380fe01f403d87af1afe3bd446f82bf013a026c04c8b77035a06e4469821f03b20bcc17b838501960fb463780f296ef0afc04e809b01322ec416f8335015e0fb45fb80f293cf1ebc51588ff1dea237c2df80590c1a187446983091de62dda3d7c8e7145623fc2c688ef1d9e240c29f8ef511be026c77e835d1e0e1ebc469861d0e4e2ff433888fb13ce3a9c33386a70d762e6447b4ea781fe1634477807d00f601fc2338ea711d53c1e2c688ef00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac1f24fd1997a23b27e7cf3f03793f36277812309d53f2e6078b4e9f9314fc4d94fc78cce0a6c3364fc593ca25827e1cbc312c53f061c889569f7f0fcc1f782ff19692e6615f8b989f7b1b1c1598f7c9f770e6c4b44fb992d20e2c4be4fb78372254a7dac2b30e113e864b4897d070e3e827d9cf9f0e562ff46044fb186020b927d7c15f16ed3eb60b083b89f5710dc2834cf7934233dc4aa4fa99b2627927d3c13702720ba27cbc0891f2d3e966d18dd49f470d0c19e89409f4325a44e58c1712753e7e4b08a8f12e93e767bf83b89f37368c1724f4185423d027ccc60b181d3e5e04583b89f2b1dbc6914f9385723e127c8cead05d13e3e4e889cb17e624ea758c9631d62249a247c48f08393e366d182e89f170b0419b83229487290c42e4d939b262532722c6731c893e264e886a913953e1e18182e49f0b1dcc384437f80ca019c1bf4f8387620ecc0074f81937a09f44df4f7f85420a643344f7d8efa1c2207cc0f901f604bc0644f7b933616cc4cc4ecf9d9e24c27bcc08b01120eda7bbcc4d13b135be6b789ce9eeb26fc35489bc9ee7270c4e5893b1c62254a607cc0f137e16cc4de4f7193c61c9c4b78f6f8a7e25ca6ffc4950839343e6ff87110742343a7b6c67d04c227c27b5c9cb0a6a269a6a7c77d1a9d0e663078efe872f0e5c1cc89dc9bab073417e82ea912f1dd46ea88969ed307847b3c6ad0be13d9600788489bc31df46f04f63857618bc1134f2380d2368c7914f6183822ee257ac4e515e93d7e31d82e6859f0b3c3884f5d8d9a1d52555c6cd15553d6e3148f598386284a7abc40317a93d560e482ea9ea7035c5bb4f518c52180a660c10119813cce2198f329e9f15e42bb88f29e9b15bc5f44f4b8fe62cca7a4c2af043d1d5e36187569bfb02ec4ab8dfd12f93d1e1a683c69e8b182c36286c7001d3d0e0b285889e830a4c3844d5982da3562137c70b0e0609bc15e4f3f8fb21e7279ec6c30ece1d4a79dc137018d3ce602184629e6f304c063806303a53cd601c80e69e6718d43024f31885e141a797c6c11e5b0ac43834f2b893e1dbc79583f3026601a4134832a9e57127c13780691e5304b41964e898d623a22793c62f1cdd3c961d7874e9e431ccc7904f23818a0b92790c2e5018a2ad274ac5350a4d368e1b8836f00d1096e1a68e95078e278c58f825b1c76047c6d148ab9156241a78fc75b1529381e2d48e070b3d092e133824a9e3b1ce439a8f1b8d3a352278cc33d07162a3c76e83c7078a14e429d8ecd13de38ea78ac53b13e139c63b38f150d961b2400783af1ce13c5e1c38320848309040074f158e9a1d3c0b08573075a003a37ec6fd0b450d7e1b0835f00d13c4e15f8a2e9e2311ac4f84ca98ee232a258cc745152e2c62766c2611d99018612e80609e1f0b240ed8b4a9e1b3c34499861713793c36307861d12693a8e4e1861d127500ee01d8ea29d4b00ec7524eaf80763aba654c03b19513a7601d8e9c9d5700ec755488980762222006c03b0019352601d8d48951b00ec546468f80761a3a32dc03b0cb52b9601d8ae498f700ec63d4c4180763102007c03b001d2af601d8abc986b00ec61a4c6d807631b2585c03b16152ad601d8ab4912f00ec44b4a5f8076297a50ac03b1429010e01d8042808b00ec0224a0980762822034c03b00d127ce01d89f29e1709847394c9786620cac0ad8c969e13183c0dd8a1704c20b6a783c5ab0c1e172a77ec6870cd53b0e2d68ec29deb09c40ea4ef38256043a770c765152935ce01d8d729dbf1e144f782c302a10b9e01d81cd1c1a177424e82e69da31c3c17b4ecf83c626ca764c03b0ade2a543a683b3141203642834ebb8eee3052756c03b1d593a9e06282ff05c91eb63d687ce9d4314fc5fe469380761a4c334484f8dbe213a6bac03b1ae9091e33686670536091a74dc03b001e203a74cc03b1d361cd273dc1e30c3217d272dc30b0ef221b2714c4c108ed28ce31a8a329c4b1b643aa46958a5a1a5270cc43509ba3a826fac12f0319110e30d8411088537b6307894c9b271aa44a74b418c8e2d026c8c77d1d65353e0c585a69a8f149c29081491cf535162b98d298d921d32688c6470e19341e15c83f699e300ec38287030572138c61a8a5f0e79087601d821d008512e625c8d8a85f70e6c16382fa99d30c7c49f4ce784c60af266cc03b0b220624636870898df02ac0834be58ce2114a5dcc1ef04492ede3548ef8976b1d1c3a18521051a12c458c4ba18076139428a8e290b3e0c341858043160a38625ccc2c7127d2e5e0af83b496ef00ec6944b7598b6265429a89a296db15dc369874c96d31b543a744618076003c442441f88c2118c24a841e96a70a4c1134b43808208a25a0c041044d2cb614f88f3807623ca16cc2d105b11a463128b2c8aaf19dc34845538aa601942ab4b3f8e1e37b243cc01910f127a600c89e885b31cfc16c4b3b8126341a596cd0d14252c5e43b8cf0960318846494aff8b662dd2554c6131b2129163638e988953025c2544a2d805a37d24f3c6cd0c15241e14b8d449207069c67348ff8076003c41c48fb8076003c44648c38076003c46148f780762aa2479c00f0065239e0d68b9a91c70d8c39c458d835a027e20185e081330b1c17b4057858e28ba01dc03b11e6015c471863900ae238c04f80990b1a119427b845e8b1b100c473858d1659) (ReplayFast.packedGroup 6 0x1dac717508f9a62423a87ec3891f152ae62708ab8a02702f42a084ec9d4f02f427643dd8d620f72379c6f10de52f863108be0962315f416c47338e662e32431c3711d4d0a663668863155e1d342bc88c3053219bc7bf849311ee38a43054ad38ee22b4c61a8f1c912f1dd444b8b1114bd21d630988749b1f32f46c74e97997a3a5a52cc77d14b138ee04a8e3a8de700ec37942ad812a0ab2795c3a720251cce3998f2a97431de45d04cd98c1e2fda011c6190045164e2c98cd883c3184c0f04f698b663da2678c77d19e12d7e15f8b5e8473018c11c4e8d8aea3a3210fc2b5043d068e2db81a29f271a7c7c9501f8636407a840c773210142a63b390a89b831dd46e0403b84ea00ea5a1c309168543ee0498095079543e634685d8a1ef05ac2c246ad8d5a07a45d750f58d1a43862eb90e10bb143ce1878d9699f733ec4e250f18e1a1e642734a61937e298449b41098f8a0422877c5b30c322dc2876c97f1376248c7088d88844b3aac0e68229044a0abc0fd4eab838e3aaa875c49b0bad439628c90e4a1d307341828eaaa1cf08a411282b103f543961878720a1c7071c50950e1891e3f1e7e389030cd9437e18388ae99971dec28c8cca94b30aec1138229034a3bd40ea83f704e6296286ec8a31261434e4bf90d312a9436e09480c6a1b3184c76150d782e60e6c6c383c91a56162c1cf89e506720cec14084d513e143564fe82e4a1a7357c4914d2d92fa34b44a950d1936226ec4988bb71369433e24f84970e19433630c893299f7255449e8cfb12453c6e78d8738a0770e1c81d50cb853a07ea7e2cfc5138943262088990a18f069401950c58736256a861cd9312a943064c586a9132142fe7ba89c4a17b266c35489a0a1770e1c6965093817a424a3f3c9c712f2228c49b413d878a0f1c13d813d0fcd41462439050a173252c2d5894ca16f0e1c47d4e8d8ed23a3285ac15502be03ea859c2fd03820baa7cdc2fd1f3542c61d683af08c142be15a83eca15b022c04483b4a157228c4e450a98d960eb43a94c239846256a852c6bd0d0a4292853c97d12d2228c49d50a59efe19a448185dea147003c41550a18bea0bbc388509f98a62742825d04b126542761158f16a13706242d25099911a221284bc585202d22364078a8f1119425619a872b08c1424e05a89e8a12304fc0bb508f8b56285c4f485caa11b0a5c0d481fa974719c45d1508b8a2e0c0c06281870f493d260f68f48a11309140d55087921a243c547892088531dcc39e83f7030a2ad20eec1dd1b4a2ac425a8428859f0b3c3c050858a12169a834c7390de21cea379c6f320d22ad268cc1611a31420e14c832c99b30acc3608cd8a1031a7c1ba873c847331b43608238968b0d7c1d383f2843f0bf40e4821e84671eec3eb8233168941fe19b83c4a0fb257c160894896671d1c1cd903e823f047c599507b8cfe173412e872885af0b5c277507985760bf43be8da307dd41de4a7834312c941d633f8daca0e71c9c731889ea0e310444b7506f8efa2b2a836c30903160fda835c963151e25da834c1310b49419e09b8068a0cb25bc58f8944a0c7352439c506181720392010c3930041417e5478966a0bb2f0c4af42ed85da1c4282dc093012a0f226d9c5491b65416636082b3074e33641f94d3d9a7a1d1413f828904152efe5df85a49c8f205472350578cfe1eba82ac4d70b15414e2b1856513ba27bc2a283510e5507860f086b51dfd414624585caa09f078c1074eef86a23bbc3954e4d8cfa3934783504d805a00ac2fa504b914625d23d3c6b50f4d3b661548ed89dd70d547754ec58a863b1246dc26511b500867768020a093032c2834d15882619f42e544719a2a0ffc21484710fae2012823c77d208b062c57a504389ca14242cf50418466198a81fc9630d52259281ec95b17a225ba81dc2c71f162d7c0a280a713fd111e3c7881b088d2fbe1158beea06f053481b503986860b041905037828603a2223c4470892120c26c5035872225f2804d00913ad40ce0f182f8a063260429f898485470acc151502f8d921c22816c8a70cd109c6453827103a13c8e17f8f229caf1b0472b502b8a1a353a808c3a7202136ae1a98daa855b20043f582aca0532fcc42241a3835e0b0c0ee81a2a04f0cb419882990491409615f8b9aa047272c49d88d312a509c6138832ea043255458f897ea03f0e6c708459b8b360fca80ec1e31259406e4a78b1f12f1402e2d985f49fd7402c7f55019806a00c4283501792be2a3c4b95015927a27344bf88a312d5404e195828f07dd404615983f2a01f23e46bb46fd8dfa1682806c945037224b26ecc79d1bb20b72805c7430e8e1aa47f95009872225ea803cad912e940160dc8ec2a00712f42658708a0031d7c61b4fff98be24da7fec2bd0e113fee49a86a9126d3ed636587671f693fe626384cb0c153fde0f9800e9feb271449e8e3112a93ede7db893a9fe70e444bb4ff1848a0cca7c0c97507223e027f7c3911fdb25d433989789fd72b644bc4fe992c2249c71889629fcf2dc44924e378a3238da7f2c9bd126a25dc651894c9fc70e1c4bb4fc99f92272a7f0c2e905c60c1c0634fdf914624b27eec9691f471cac7d1893f163e255a7eacfa31faa24fa7edc9e51f821d127ecc0af05d1227e44f89689faf16441f94fd5869a255a7e9c6bd0ea50f9652088588257)) (q (ReplayFast.packedGroup 6 0x2d543158f1b145228e48e59143239f28a422789b11b6e3c6c8e68bfd1369473631584f71a05450e3158a39089e3c6c6db83a50a1e13ac8a1841112ea2e5448c5143a28625b28e5c9b912fa0e945ca8920a39314842918d8f2359323664689d89e3728a478d830516aa46928e3c1d905e53c6e2958a291e3621243b58f1ca1af25bc48989a11b0e256a78dc52b0ebe3c6c8d2450190921404287844f1f8218ac1d28a291472471c86b91bca38f25d48e5896ea1af435c8e48922a1af435c8dfd1c71341435e8df89af115a21ac474895d21ae260a8dfcbdb173f432427548498c5628a42278a39237e46948e18b9f12fe2a3c393896b0ce2313c35d8669048a21225cfca29234a113c3158a39173e25d44b791cd1a063a844bc51cd8866472e4fb896c973f18ac1d28b9f23932f6c48a4b9f8c560e9451491a5089e010c5cf91c797b6264a5cfc17317b626942c584cf173e27dc4c151c5854e0f228e1c97d13b247065ed89aca37f18ac51c8a291372113c4d891a522c946f64ca89e109d5459680b872717fa19c44da86bb10d2180c8c786689f831dac74e83690e6e2ad47d3812d22c93636198832b02b63632708ce11203e3f02627cc4f13b146ee4d289ad0ce626a28dcc15709de46de4c78411138545761c88970889f113c8ca862b22ba071c65386df236b3054509444fa36a18ac8ae81c70bba1c5c2278a12a36b45740e38ca70dbe1a428d9c97d0a6a25ba8d8d01f19412c0e8b08b02906f46543628836a2bb18ac8ae51af8ade167a8d6c7270e56120408b8f0aa3570e443c351a989de13ac05d853f124643fc4ec51a7884610944ef4a9b8ef22a6a8d2cb75135a26e4296899e86d71cdc39a836b18693d8e71985b90d013d2670182c30d023cc62dd8710844b010415d83091ec6431c5a140318a2200c20fdc309008207ec113403180620c24020823d02fe08947988f4920313cc611280311e61089602082250c8e3272112c031047a05fc02083091e9200d40208309006208f40bf82251e9307047a4800e844b010418480331466191c112841ea347127c2aa40318c8e00c2575c21f00d100c606b85110612010401881c11d562bac007842f083d0abe0f882af044d46863b38aca9eab368c7aa80688f4b14443d240b1858a02c416f42d385a61c4225fc4bf0996169a4f5c0a5024227aa8cfc34d0a3905060a0813f05e943264d090c9138946368c6899c91971a2c46587049c1b18a4706519d921a1bdc49f519b8cf219ec3ce4845801e21128ccca9505421d3236cc6d90e99465e3198b809fc33e9c7f04cc9999202fa34dc69b0e0d46563118600a1bb43744d95093a12613aa8c9c6bd0ea93f4e3b38fd2a3230b1c63a518f835207d20fdcb43034a07ea73ac6c31ce909960e685e084930994124518d931a10444e049e1932a27844d8518b92be0e1c4b95189839601a28c3c33913dd20de3128b2c87031e2441b427587de0fd41af8da304ea04c41c05185a2ea26248c1c61b137946064cd899716d6267a8bfc5ad181545ae31a916a996b32d41f9517d8d8618b4302423d861208f28bdc1c70bbd120e24384830b0545e64e885ad1385117e021845e83930adc0e482289713133c5c4483d907a1ae28bbcf8b12a545d63078615130d45ce18182e69a5b421c7d189b91a5a25a28b8c7671cf13e2e4b48f8b12f945be4e789c10ce627528b6c61b0c3a24aa8b5c1f10c0945a60b883c699871d7c66150b78d86281a74dd0b71d352d4e85683b511ee2d4a7f2cfe512c53cde5098cdd03a2019c20e48bb9e6e22ea368c6d10cdd443e887894a9c4b0ec471251679626003a8b2c8db0661458e26384cb0c01383e7078332a2c30a541488602a2bf0a5c14d8602a21f265c8ad910e94132cb447b8a090c05457601980350c0d456e15f894aa2b326844c88955127a248c43889c4965b181c5968600a18343044c450e58eee19148725157a1b60cc2866c5b30cc12bee57d90cd130d45566408abc94b31ddc3228a5921ca0112866d0cd1379454e13981d4a2a304bc1fb514f803e0f1a506c30f1419210e1d58750907342f44cc48279092210c413884521de20e28a6c87b117a23e44f8514b90e622d447889f098a3143c62847338ede1ccc47150eda1da25aa86ec95f21ba25ca84bc53f210e05cc84b51498c8a43ca8a3c3352271420e8418330a28b1c3438182950579450e5ca8910a28326644cd892d130243be35490eea27f267c4908953138624ec438898ea27b2b644b9513b8ce6253a89cc72b0e52427c3398a4ca1a7434c4aa5137817603aa89ac2f517fe3f02899c95f132a25cc48b8949066e2c72898c63f21d1434e15f90d28c93143c3248716915f0c34457512fa0a62b62896c75f0db9027e338809ea25713843864c438d32310a894c1c72111449e03181cf1429383e7078248a24b0c4438c512381e22762890c791165200f40da8210a23f18dc69c511d87661d4288dd01d01e544663a38743070a1a9c62051178722096a849d09305b53c6e78d8b78a1ab05cc0b880be97272e4c86a51158f6202fa7b7cedd1ede1c9a889c77d05661a143608704a2230c2c324872094b30c2c52c8e5a95db1ddc32184e515d9443e58e8918a21b1c2c304c6090e092da61d68b68a2170eb4884c75f220f1b2c3a75105801e210a881c30f189544063428f7ea1ff) (q (ReplayFast.packedGroup 6 0xc6c20483c7078a046c0a181e500c22ec46bf836915a63e1c43e8173107d079647584eb0bda003c3fe87f1004a22340f28b290f3a1f144008d4718e60fec59f488d91d6003c3fe87f1095e15746a3887d0f9600bc3c6840d2209102618d84ed015e003c32a8885081223ac276812109d619542f6800f0ffa1fc4012888d081a0794882855d152300bc43e4409866a063c7b285ed025e23ec126834904b235fc1e48f87107e05cc43e875b186a1ce20f2c4eb081211fc2938d47014605243e487c70f12277459f81e505e52236276812109d61ff43f8802500b22ca415f8d671a621c440d083fd0f011956475812f11f6003c3fe87f1004a055c2758eed151e1c9c395826109122ca43ce87c5101a351c1fd84af167e11cc32a87108bdb23ac09788fb001e1ff43f88025070a17b423080110a6a1474776888d0e4e13ac19a834f09120cb4594838d071e03fc40088c78a4612bc74a45ed801e004409788fb031e3d941c28f1f10fa23ac29685ed077e3a442c245ed831e3d9447588c7070a3c7c2f6887d0a5a13ac20184ed001e0afc3fe802505b6424c0d690a30bbe2a34351868d06da3192463c12f1d3517b66bf85ed15221a1c087812d157d209647f8e150e2117b60078d7f1c1e043c031836718c9125629384810e4d063e09788fb072204bc47d85ed08c23bbc3a2849511fe1ad42f684610e8e2a5c0c7887d001e1ff43f88025005e441400888eb1d7a14742b48261104917b60c7887d025e23ec1c888c711fe2b4c6bf8d670f0e2a4c2f3c5e70bd217b48504a9391f6003c5e88d08918f04bc47d8391092b003c01a88f30c5e2f7c302418f825e003c71591de825f003c874887d025e3d94715800f031e12544078a55105643a443e812f1eca2f044638460892b43a443e812f1eca003c1cd8a6f101108f646188fe831f35fc007880921d221f40978f650776003c012855f14de1d0c1c2828d057e3a045e1880f031e20fc184823d110a0d8c549423d8abe14c46488d2b167616120c7c00f19a20042097c8f321d2003c01a812f11fe0aec8be87670c5e1b0c886412f847a479447590e910fa003c41f818f00ca04bc7cd801119a235fa11ec495220a23ac874887d001e08f441f801119a235fc5e084610a3a0cd48d0423d96ee144411e51e5892a441432385e3057607ea24ac8eb21d221f400780110a5a13ac20890a3057618ec24a416982d23a5a874c00f002200bc88280f91ae643a447f8615057607f43fe87f1092a18ec475882b0b561e0c208871114322d2412f84eb1f9a0b242998fcea39f1cac2958de0a1d3003c01a88f30c5e181a017c00f006a00bc284901989ca191c2314e15801e00d447989e70c0e211431485ad105520de15d864718911256007802f11e6089c11182fd061206b46bf9025107d03e607c91050c86003c01a802f1c2a2ddc2878507180a15ea07cc00f002220dc31588eb092a20ac47f86451aea03e447d8f37110a1dac4fb852b1d3a228c407483791d6003c24a882b00221044275852d14b621f2413cad31afd1256007843901f200d441b863711fe40646bf90e9092a447c422882714b616cc6ba861908722dcc8e74827801e1d7c4134495801e004447580f9203235fc31b90e9092a11848f1c53517a5125631b876b0d2e175c20e849500ce451280cc00f11d6004480c852b0a6a22143b58de4a033003c0088637203222143b5869709d6100c2f081ad111e1cda80cc0f9163e23ea07cc00f0ef203e44759019147235fc10c801108c214d46918b25107d406607c800f0c6e20ac321910511d6086423080111e6f14d44fb40f991e6003c0178a490ef203e46bf83011e6e18dc5d488ba9e6f23cc007802f149203e451c8d7e9493191452440f9a032441400780111aea0b440178b771e6e20ac438883f061a144c07c4f37801e18dc79b5019801e00d40178e150af6143c80c4e158a2a190c70a51e189ca11728efcad911f53db634b8b78953b1dcc54e4d099952203a670cce117ea34246b58ca51001231e2be800f0ffa1fc40128011118e1d1c64483a117ea2d6c3958d2b1ed9470e8e189b8a3bb14242198506a3b704e42ac51d9892a126c2d24a0394060b1c4b451cfa21a473c1374609960645843638608a3af02e427651d5866a147278dcf1b0a012d561828b54a39b0dcc34b8e84831b167c2d3813303193a9626484629a432e3c7528d20a2231dec28a91109dcf147439384eb04c204842448b290f1a01543db88031062475477380bf05aa47347b187109dcf001c0528ee6a3ab13ac2448411080a1a048e680bf014a028c38886551d29473627584891a623d243c05165800e028c74a85230d2312bc23942159a1a189434881a5042a3cda424cb55060a3c6c514844f0c5628e48b291cd0ab642dc42451cf89ce019c15e48498e462d541828848a39b473478d862b1472473c8ea8b9512fd475678d844f0ebe47544d2829917fa26a28eac62b1e361b0c3af8c630ce2335c38151cf96aa0c1c8e689230c56301422789191e362ff448e8add09f6340a8e6cb55060a1c8c39f8848a30f25d45ed89a4a2cb45944d85143845e0c826dbc33b230d2d568a18b55198636dc78d8a29089e47348ea91cf137147568e8872723a727642af89aca3a3313c8e5c55f2375450e3158f1b145228e48a1899512de0e945ca8912a287) (ReplayFast.packedGroup 6 0x1a24383848d0ccd2e2e574800e96ef18bc5484b0d961a199a5b4c53513412c9e34484e30e052c367148d02952718bc35d8a918c0600ce0f7803295030d7c1d483f291ff0c34289872091f71de46918923134226ec3bc89af0a5a33444aa8c15119e2e7a463c9f71389230e28c8a2691571b1c362800e911b2494442c1e3181921f6362876718022c9c2618ff91156282a41fc7691cf120ae2bb8579086645ac00748278d863552412c7650ade1d4a407c51700824062404c69715a91ff63209172802315e42bb80108fe300a401587fa8fb31d0c14687468f230c24540436d86d62a342a8836d0e711db63b087168d471a3432dc7350bae195624d8ae48bdb1ce42a8865a88ff1db43438cbb0a9e154439b8c3504ce27cc230c6bf17b1111e208891084d30da4198902700c6019c1348555157d102617288db22ad0a1e3b583690e6e1ce424f823d192e09a40348fe1026e069c5c5423d86d21cdc39c8a3d151a1a8c0968fa7038e409a0f2c76316d22db404dcc1901f100be2b79198801f003c7b2801111fe1b0c461400f850e03e46b9809b08c200bc6ba81e5047a211472290a3002223fc00780350c462cb21fec547077b19e4393423d802223fc35d88c283cb026c230823d03ca004447f86bb001e0c6c00888ff005e35d401a87fd0fe2211471a860d0c4618b4415910516d62ff476185ad16a204940db8e7283cb003c407839b002223fc0f2874481370a1c47d83fd108a0ef4444809b10f90ffe16f82db0242098473543fd877a003c14388fb0e8a1d0c1cd880f06c60ff485188971c5621f21fec02f1aea03e46b9800f178235fc2d68e8718510ef6353823d802208f21c0c0350c150a1e00888ff15c6079635388c2831f120c27540258072111a008c0f91ae600bc6ba811911f6185c0c78f65001e00d43fe87f1004a2ddc0f183911e1e0be45a5870f05962b640e987450bea156c0a686b513ba1e7c28387850f82108c1fc80d5220a1424008887d09d6369c1548d0082330a1c0078119110a0794407837986c62a72143c00f01f235cc0178d750c2e063c8148f6483cb00bc6ba818f0b7a3d9208cc18f1eca00bc6ba800f023216f4407411983ca003c00880f91ae600bc6ba8617031e3d943fe87f1004a04643a28747152e1ad40f189f505f21c3c59f90a1029a0fe43c784eb105214d41c04119805e35d41bc800f03c60c6c0f2828701f235cc0178d750c2e063c7b2800f00be078c2fa87430d6a2b043fe87f1004a1c4459f83ff02322022143c0110fe2009438785b70b6a0bdc3c480a1050d0de60f2800f002203e46b9802f1aea185c0c78f650ffa1fc40128741029e36941bc81e316e2074c38785b50f1e0bdc3c488290142055c27683818a7e15aa1bcc18f07423d920f2c1e5031e3d940178d7501f235cc30b800f0ffa00940f183a10746074c3d441e5831e3d9400787fd004a1d143a38a970d6a1ea42b4880883a72b0435984b30bed065630b8bf2831f003c07c8d73031e20ac2d5819508c21c4439f802f1aea1fc401281d321b235e42d5861703c62dc416582c915662ac425a83f907021ae20e9c00f01f235cc0c7882b0b5623ac0ca84610e2200bc6ba8aa90c2e1ff43f880250362004429a81571a2a13ac20585c913d61cb20cac00f031e20ac07c8d73005e35d430b81951afe0afc0dc8bab05b619c419a87370eba23ec0f18d67077a082a0cac0f91ae6003c0c7882b005e35d430b81950ce2285c0d687591e3a3e9c55a4195832a00bc6ba800f178223ec451880f0a3e2afc057852b09da00420cac00f031e00bc0e9837916f9063e007818f110a06540f2831d86d22f1a0f2c00f002223ac01781e510fa14b42758403031e22146bf82bf145e211434682470bbe11dc03381d0848f1a346a941e5832a003c0c78ca911090656007880f031e22140178d7511460b1c47d87110eba16cc58688450d1a28f41ba8246831f00bc6ba800f002223ac3fe87f1004a14d40ab851d0e4e13ac0908261091227bc0c7880f03c6328418e88c7072d063e007801111d614740ab81210a6a1c9c13087f10ffa13ac24487a1105e2ca43e2879d0b7e009418d8d4707f62cfc5178680828718a4303402f801e004400788eb028614d4442852d10fa209c09788fb11d6050c296887d0a6e14cc2f681fd001e1ff43f882bf1ace02343ce87d9031e0b7c2778195037e10440179104831f23ac0a18537001e1fc43fe85330bda04bc47d82bf011a27bc3f687cf0f0e14b40fe80bb212239841e44143801e079440782c7031e3d94475812f028617b43fe87f1004a1c4427590990a46148470a83fd1942119c23f88ff034216ac2d98cc121462114126868d048d079609788fb028623ac0fe800f0fe2009418d81e5057e0b2c16484ed015e13ac20485230a4220ac08a83fb08222cfc3c587810f921edc3c88107017e00fc0b3814501d107960f28d7f025e23ec0a1800f09da02bc2758409105610448828e51110a0da47c3883f172a2a42204cd7f039a147c84a82e883cb04bc47d81e5163e11820f2c18f1eca20940c78f65145e21143ac86bd0d0e1d3c5868b7d06523bf20a1c00f0caa22140c78f6511d617b409788fb0ffa1fc427684eb0286203c1da8ed7058e32840a680a10e2238541fe88ff13fe157478f887c828704bc47d84ed015e003c32a88850bda)))) (q (q (ReplayFast.packedGroup 6 0x11bc2004cfb857e078c5a58ff4994724bc4d389af12e230c646b89468deb0c041b986f50e6d305e6b98992960f019c03185552101278686289a08e671f8432d915b0e6608644e247338cb6051431589bd0c8a24cc0f182f3070a0e6c39989608fc3051431586450cb608643f0894b126625d44de88d713891f860a286450c5608643f0894d12ee24d44e688471946258a423c1450c56269c6548bdb13651f860a286450c56190c10c87c30fc2211c49490711c61211e0a286450432190c32d8ad921923fd23f0c1450c8a255449289471282228c49f8ca917b625223e1c943125625b44c488d713211ece4c3894312b224ac651896c8ba33c6c1418e110ba21b4e4b5893d182e27322e8cfcb0b2b255c27ecbdb12bd0a0e4d7892f12ba16f44d3426d934a24bc4a38915103a264a128c93f12b62584493887112b106f604480870db505163b587190e2e05141368ab509fa1ce41bb8f1d0a260c420a2c76b0e2e142c3b587170a1e09b455a876b09fa1ce41bb8e9d04321a1c87f8f1d173207f419a81130ce2196c0a28595221e16b448e8b1d1335051688788470bc638445cc91330da60bd417983230642029c0a2819d050607ac3ee87e10f8e1ecc3e18d7b01aa435c2e88cd104a206f2423cb99147644cc86b89e112862444470884712d9278620884eb0b9614b430889a68ba317446038cc48da746744ad44fd843213f22cacd5d129513f613686d30df61b8c55a8133025a196c343852b0d3a19c43b58c150e321c5c2ca851313c228dc15983d30e662c1c61884fc960f2e645838cfb12892c1e5839015a02a252a583cafb181e2c945838918983726a44d38a6b97e624ba27ec4791836003c0b184fd0c0127863b587170a26165460a826d0d3e196c3438b0b0a5645ac8928a6b13c144963b587170a2616548924a6b8a5629aa8b5c9551c6b26ec4d08e35135d1b4e136869f0cb61a1c585852b0ed61c5c2ca86d3146e086428789e114d625544dd89a1219246a2535c65b0ed629ac2af91bc94d729ac4c951578e9e05843a646d384321b4a7c3c3af07e533ee4cc8997175624b2369c26d0d0e196c36985950ed61c5c34f8ab502662c2c01d867119f6144c8ac871906223e1c6848e910abe251c4d38bab125d3e1e1f98385184a1d2415f90c299f71dac53a4b078b9a3e1c806476f92d60b044aa46d38b2a1dac38c871704da2ad4099869f0cb61a1c585803b0a561dbc18883f3070a143c10c8e150d4e22ac1d48b990da626d460e8b068da733ec8ab86d31325455e7c38d090e913e1e7c39015983a253a7c3cb25183a247267dccfb13413856574910c8edf144c38b45958ed61c5c136869f0cb61a1c5858ab50ce228e414386dd043214ac78d850f0b2a3e9c0d6876f058e25aa3b7cafb181e17348c389b08b2b38448de90151c2a157c7c389a684db1dac39a873702721c5c3b7806904da1c342ca850f21e11dbe3b587190272019c867854f092e0f6c8a2876f0dba0df232dc6970c6e1dac32d46558caa1cd2148c29f05221c128a8c949172a2502882c76315e5440e3a883af001d43a60c5877d07ed310e31c8c42a1b3127c1398c6d157a1a92851c2b3075a0fd284dc9370ce624ca683cc3506ea341a84cc69d0e6942560c585170b51111e2238912a1230dcc814c7750e79406608083229fc31ce48d187368edb142c3b64f9b9882020a7c3c9f5125d0dee1bd8a8c9ecb18fc5c046f586e62ad437a915105c93cee0f1820f16e20a94353910d0aee281a78ac2bd0e0d3bf63b88c35228a1cf42718d48959330d45644e958eb615526ffc44d1bfd15ce2b98e94999b1a146664e9b940a091e24d82469d2b15d4007471d8d0a09142eb84c519f23aa238ac6430e39030e07480eb0142030a2fdd0c70bf61762360c6bf0d82003a369c55f0e91131633484c50cd91b3e36783de82b30564045824306560a84249c6690cde124c23b415982b2102417141599d2a0564122808282b30cac19883b702b6056400785770da62db438a8507098219ba74acb3706ba0c042044e918ef2348c48b8a3712622a244c2894910e22652743c74d0e9e30dc0b0800e9cf314b44d74e2b860a314267bc9f713291dbe2a9876b0edd0ede198832b02b60eda3b7c76f0aa60a1c2958e2b13c308644f0896f237e26524f0c2191c5e19244f08cf7128225c4668890e99ef2b6467b4e6b87660ec40074e618af2003a715c5531c5626544c9855f04322682715c55b0aa638ac3a6875105420ecc500800e9c57154c1438e2b135e26ec4aa8e2f1c6b33444914e2b8aa619243b782870a5629ac2af89e1929213b427580bb13c2440c48b4a6b928e268c324898312e2457487f891501760f8c19a87370d2e34948c3476f8aa60c2c1b18b8d0ede127c2aa813314d53856623901490a7055c2758dc9017202cc4294e0f9c9a1ca43958cd90cfe3c526f9c24506610e7635a839d0e89369e3be909a9aff16d43884119875e0eb408c4d458eca35126bac41f0c0e07bc0214665892638a43324d738abe26526a9c9850abe2642684c9c51362157c4d24c979be621ca632c3a9065530661d4800e949f293c1b982fd05761dcc55a8acb026610a215ac0690aaa0ad48364a4f8ee60dcc17e8abb1e760b92042c62f149d020e04080850106003a332c6650c012f7e39389d897b307bc01a4bc18d76) (ReplayFast.packedGroup 6 0x1cf40e58c349f2b186c6224f838ae2035c8ee43fd8a92475a010ceed07fa2ca40108e890e8927c67268cd913e13dbe1c987449ed7159400f85849da715947694ee79dce055a7b1c2c5016a0b7a78dc5730ea13c4616387890f0a1ea41cb9142887710ec2754d538e46354a001c0031ec527ae00b89ea8e5f14fc397450196aa1402779d07d22653b265aa8f1a9d231b343334e8392762f844c7468fa36625c2262c68f098939e628385790aee0902718c1650b4104c629690f6824f04c40938df29bfb02bc0ab465b8cb626626e8d03513b103e6008911d01f135ce4dc897d02e624820d5c1c7035535767b589989aa7227c76e8f6f12dd3536755808298ff04cc1f94a4f86e6293c39b4c67861a365a58dc5430e4d2be60f186131ba10ede04383b694ff0cf452546b780ea01dc35b4a3587560fc2504c1611411289e4d98d4d137507568a981d500ce43c2461c9410722255242ac4db08c50c3e1878e828dfb1454513447f8ea22ab436c829d8766003a11fc29d03f1061e0478bed011e45240a2823f08fe178c047851314b61ddc31b86fd030e24f442a8895124a234449d91171251061e2f186fd0106061c4aa894b21723be45a786a71b2624fc63d8c41142201947bc8476830f0afc46181870d821b9c0c08a34830f178c15f88c3030e10dc12080d70ae2141a0c3c56d030d230e2f18c24830f178c4618507086e12ec04584c90b4e167c0c3855900ce127c7fe48c383c6032c3fd46fd9a8a15bc0178437001e035c283447f929211fc4b9423f828a023c37e823f14fe230c4a64a7f811e230c4cc897713963dac58f477b8d7a1c762b7874c8dfb08fc4a48973028a11fe8d2847e847f2fb404741d78c7e3d6206ccb75163d023e06c808f028a46940eb8239047e25cc23fcb1f137108fe0a291a5047e25bc48989a1182e2e5211fc1450472469411f8b2512410cce891897e84a3210448a423f828a08e48d28b1f1ab908e68d2890b128e25244aa855f22a1075e06c808f01061de451b823f09ee075c31b91b5218e181c11c8947129225544a6855f19d2317c88c894e8473023c06c81d70ef218dc8da81ad1c6a08fc27b90c70c0e28dc0a291a5010608e41998251164a245448d890d0abe317c88c891c866726044cc895b203a24b430c8b630e3a266a128d025122d08e651b831e83af03640a291a508fe28dc06c8145234a094451b80d9028a44fc11f84f70106075c199862b15d2340c59686070752451c63341d7946e09b406c808f010608e42f181d722b108fe51b877901b205148d2808f01061c5c53c863722b209b437e8251047e075e2af81d6888f2c9427584471231075e19991592232075c3a146fda34a11fe4a2894313ee252a128d13f0e560d0c128890c866711fc4cc423f8ef21c5c31b82399d2226c20ebd159217e1aa485e8937103a247206cc0830a16354c53f877b0e360c2c0a2862b0c6e036421b83330ae2003c11f8b990dfa075c03384770472309237ecb99001e020c63f824118490cce0a2877b14fe142c2838b1b02a61bf42d384e30e02476c57c40d9811215b426e80d90a0e169c2cf84c907ce06242ac849f0e1108fe11f83a706663bcc1954d538a16283c18887770e35283e3228a5a811f328c0478a0f0ebe354c285802f0ade3b245cb90ad1f55354e0a280831946283c3af8d291f06354a694c5771a5135764b78b25121d283e50785771ab91f0e3e189b49aa746947d18d52941f283c6aec75f0ea1354e4be892112a626e485d896899f725bc4878dfd1281283e2bc9109001d09060418241092513d63af8a82811f1d7c651808f06221c6c27a90b6811f020c319808f141d328e65185790aee442c0074cf7922a264c812894699471d8c5f2c751075e0eb4694800e8f871f0c4cd4b8d8d920462423ce7913411f862af8c5e8f8724744d48cd1129d196e48d89a7136633444a6422b83de28ca10cc46d1e21051610c81450c56266411582870432196c4cb919112b508ae10c81450c5608ac4cc876b928a1bd62d58b488457086432d899684330514315865b04561bd410c8ca911122e64612421984563e5410c473393ee250a10cc2190dea08ac0a286430c56191432d847f0e662e6415f8b8d17ca250a399c65b028a191431586430dea11fc63a82198dea086432d8d090e651bd60a2822b0ed61bd223fc9bd08fe2622369c5991a0d17462a78a5e845708640a28643045625b44c185d112221b4c4c28d530f6714b45ca46d3828a1914321822b0cb632a456987b28ba30514321822b0c56196c322876b0ba23f043e145d197521eca115c22b0ba20a1c0a2862b0c8a0a0a2e8c22b15a608ac1438e11028a18ac32286d304560a1c0a2862b0c8a174449489770b7a255a2e8c22b050e1dac0a287e10c8a196c2e88e990a562f6c67b47e1850e051431586450cb626f4825896088ff253449a8871123508ae32d81450c8a18ac1158977139a211c7f2422b828a191432d822b12ea24a44a084111c6108ae32d81450c1a19143158ca30fc2156c3b5847f1296456c4998d09138a32a4285839117e6258438d89bf066e0c4465d83210aa208ac34986e70d8206045eb447f8b5611fc4aa855f12922d3c530cca9127d11fe0a286450b561044315865b057e33ec42a88d1127a159c2af8391126232a41798fe9066e40ec23f8a610846)) (q (ReplayFast.packedGroup 6 0x1c8c0398671070a027457983a9189e22ac00787470ab60ee43398d090efa137470c870908f20f5c24885a487731834317909b0e4618b404e8af3189e0e143a383b90e8a178c47c82eb14410ee6391836e85d726fc8878e5903be34f414082bf041e06b42e490ff00720d7487b82ff05d62d84891409d870a18bc84d872300e6178c65282c7013a22f447c83b91942077c32c8b19189d19664df867f070a466439183af2376003c251914d068e40621dccca5070a1c8c8dd8103058e0c8c17a8725029a148a04ec723194a0b1c1c29199013a313c1d791bb001e128c1dc810305ea0c8c193814d0e4a196429243b98ce623c443988b50cf60b1c6758ca103be076c89f8cc1068e0c8a04ec2c7070a1cfc1dc813b1bae2a5c72c8347227d01ce39185e3233209e40398385074e0eb46278a97194a0b1c740914300920d1c6eb8a2080e71c8c04e8073189d027636387230ce23cf47da91bb0ab6133c412809d227501ce3918073074633863a3836f8ad246ea039c7230c5e183413c862d221e426c1dd919906de44ec039914323962fd2652c9650ce62582510c8bd163101ce03780730ac628843a18ce10d5e19fc4df436f8c5e0acc13c862d221e426c8cc86710efa3ef42718ca52286044c590806921fe0dbc87883f305fe059487b803901d602e48914ca58ce23ef427187230c5e18b4887909b194a159c8dd4ca58efa0acc5e18743194a1abc87b896503162d128ccc67d0cf226fa57ecafd21ed461e2ad8723001e15dc3a38c4ea30715b42b8800ea2fb1f648a1516b915623dc30251658e4646ec5bd913b1e63143489190f70a6a13ac2088f30a2b345d48c1502f8ece40ba8a8c7050f321b6a7c0c513180935f63918d7d237539c64de8673138d395672a862b09ed39566078e3922b61c4271fc60d1caa3c32578c71315e135d65ed91ba95e31c8c8b789bd137e2bc4183915b145d2bc6391916f0a2626f44df8a2f15e229748ad4cff8a6a3b9a578c72322de2bc4627875f19fd2bc64de872322de303c84d8f751f02146c57d8b7089f30bfc6d180c51c7e0fc202ec77d115601748a344f78ce21df427c8435228e454c27b4503875e3cf227bc18302761df44df86790cf623c443988b50e46020c27b85031ce2169c2d18c4f09c61564089812d1652058c7448af089f319c48a984f923ba141c887850d22a113e6574808322ce13e406b91511aea443a8a9c77d0ada15c48a351519e6243da8a3c8ab001e0acc3824f31a24626fc33d88f110e622d439191bb0a6a214c0e0c2c91e6102160e0808493b7276c04144e7892e139a89dd13b1361450e89f89bf0cfe453289fc67b0ce6452a89dc673136944ce28b8e16a24b19cc33f88f913e2271a891c99b0ce6265a887c98b0ce6261a87fd13b129543de48e8673123143c63be8da307e20fbc0c482b900d1435e2b98752a18b0b1c60e50bd8ece1b0c38184bd1ce942ee31684db0e052bce3b386c315e5425e03f829100f93e1e0c18f86a0fb353c839cfb50ae5412e15b8d109117160c2c28485111538f656086b31c7940ee6f58e0e992b0d4c64a87289fcb007c0bc41b38366173a7eec2bf1d012f763598a4696430afc1aa8b210e55299e31782bb1d661c1c3be84b8947f15a41ca87468b8b062c3be879089d3171427444fda076299c27e862b12b628e43bc8e5b127e1c8451f8927061a258440e890c94cf143c289850b121a299c4ac4215842a2f72533cfdd12ae256c27e862b147224fc05d814512d241cc338895b14ce13cc69284030bae25827eec1451fba24fc5338fe4a0773f7449f8a6712ae05147f2cb1f12d13f7627e8145109225a279dc1a503a1299e533857d028a227a533c4fd1452257a426c51915c120364fa870f16e113f64ae84fd101a3f9431e850f15123014426480d94ce256c4ae903b12be14b440681451fb92036825896b2076257c4ac895b12ba258c27e86370ebe44b456f8927121a186401c880d0ab62b744b285b31e75412e53389572076257c5ed895ca07713f46cbc50b1449299e27e895d12b605144b485351b2e2434467904a944b18dc512484d988e25aa27ec96312ba21344b584fd12c2256c486903b10ba236444e907d028a38e44b489570a6a1c9c77690570cfa27bc6f58c471fb615a4533507da09614d40a28968a0972c9449f503b92be14b42af8c470776217446c889d028a25a45fa8b25239113f6426896b12ba2fb44ab851309fa255c42e88d9113a05143bb896915c2445c49f484da0762a2481d884d0ebe143c38d484da076412c4af87611099412e0a2903b12ba256c825896912ba41c64ad85351f45412e4ab89690afa0c1c7f29096a07725844ae895b028a25a429a903593ee25626cbc30d0c6e365a2f5c70f0bd60bda7fec64718653fd651789629f8312dc1408800901b14b4275880d12b210444b08637074a28e44868b9512ad20362be81450c8620344b0896912be14c427584031c3f1c9c33885d6901b05144b4895f0a6213ac0ab885d11b23f04656840b12ae2ff47768e1f16521f144068fe98a4614848b2810700ee11ca7f2cfe51d76257a7f2c55f12d61d7c60a4fc192b625741dd853505a2217446c872b0e4e19f47858b0b824213b2097c2bb09ca191c41b870d0d0e1a5c34f8ab51616369c0c484cb1a320fcc150812e83972adc34b8a5f194e) (q (ReplayFast.packedGroup 6 0x2bf426d858782321d4225ec21f22761c8c8dd85310ece2bf42ad8825099e12f408c827905661cac19a858707e520963388fb504f315dc730421f8ce2087c13c84e520e61c8c10f855b189e46ec412912284f3443c13c82bb043e156c88787230ade313c3a383850e861a9c13c877d0ce23df4271859120f20fcc53d90fe843f1df43388723043e42a48dd88df01fa003c7c383350a3a448a46fcafd11be45d425290f7221e0a9415d909b0072413a46fc723043e46ec25290f70efa0eec57e8053181e2b9c8cc867109ca38fc1b7909b177e0a94891851d0a6a237c592871103c60b1c10780911e152efe854877d01fa003c0c18bbf1f0d0dbe3be82bb15bd087e10f80531e1a1c8c6078c4f15fa38f484d84a521ee448c46f8bbd06de20948dd4c8f8cf6317c13e8e0115fd2ef60298c0f15fa41345739199228644947b489be91bf448c39180b902ae46ea13cc0531e1a2bf484d84a521ee1c4c21c80390c9609e4152904e84f3014c6078afd0efa19c45b98704843f1df457e86710576237c0c1818904f22b7c8879175043d2b7e2728d10843f0e1415d8723189e129457e8053181e2b9c3388439008a41343a2874704fa1a9c7ba88f91efa138c26e91bb00d2003c47b8569074e087c83b903a84f3237c0c481830e46313c2be8afd00a6303c573919915be138c27284dd00d241e4887800f049a43fc8ac8279209a38f45de88f9137e323c1aa8fdd2249323e0298c0f0e46313c57e8e3d209a2b9c8dd8e0f0a9a1c8c6278afd15ce0e8c7074bbd8ce6317c13e8aff11e2053c7008d4b16c314ec6474afd80a639c256fc2bb0e46313c3be91990ce23df438686a70c8e1d0c8dd910f0ace15a43a291650b3e14ac395833507de0bf487f83a106aa450a46fc2bb0efa237c1f98acd066a43fc53d8bbd0b4929ee25290f7066a0afc58e8723189e15f4573919909c60d7c652839b1ad21cac5d882dd1bae097c091900e91bf0e143918c4f0efa014c6078ae70e8e1d147ba8673117a23e44e391bb0ad240ec5a48335159643fa252d123094a156c06d86710e4646ec0a584e50a2e41f462788258a6a46643a187470fb2148c2908147096220948a144a581b61df4822814ba21e1c8c0298c0f15ce46ec28e853502ae1c442758121014a0b5420880bf137e23c43da919a81fb1374817409b8822146c18690e5008e237c07e4073a21634a404d40538e4601cc3618c4f115604ec353805322de18ac8cc91bb02963fb451c90ff0e861d142b383a122863bac891414b8e4601cc3618e53189d01ce391805322de01cc627814b0ef21ddc7f68d752275052e391807300a645bc31586710e06133c2528723189e44ec391814b237512963918053145245ba039c72300a645bc31586710ebe1c0c039913b08fe13f46be90ff15be129487b447f8ebe11fc25e8e86894b1c8c029916f0c5635f487f8a39169a3fb2039c72300a629ec8b7405380e612943918053189e1b0c89d872323761bbc7d9853522451bbe3b28c370aeb15cc3a6405380e63fb47f78eef00a513de15583c880a701cc7f79199152e014c035806d2285014e0398fef1fda3b348cc80731fda129457389ef102e014c3e78b2910421f1456c855b1fde2a5c3a2913b09ee01d40388e590d620a2c14082c705960b244df82f9078a0f243c0810701961c940bb80e10ad64774293910f07f6112e30d844a89ef1c8c0398fed15b23fbc54b919906de450a252c72309ee01cc7f68723237614c439583510dde15d445591990ce212942ad855d0ac21d548a1838515fa05cc1e4858b054a0a9c26787070c5e426a57ed1990e4646ec252856100e63fb4298872b06a215748a180711a8228ec51044a58dde1c8c0398fed237614c43958351066a15d445585830b0a133c0b583bf094a003c8c38435099a14962338520894b466413c9083228603fc25285248ddf1c8c0398fb30a6246ea2bac72309ee027636189fa80e7027489d872300e61b0c27bc659189d0276391809d00e61b0c62781830efa1a9c09d91990e4627943a18745194a156c1d082eb0b4a14ac39591232376055c2b3812122850bae0c1877d0dde138c5404073813a04ec03987230bc619c457e913b0efa3acc38187052136139427b84e30572443c339861b00d222f447c8503189e0bac58c8385073632941af8c7c8a0715d42814afd813a01cc33887230cb2313c3b3850323761c0c2ad853119ad196639186592375288677391228cb3157c2988bf51a5611e204ec09d001e01cc574409d915619c4039805d22761c8c04e8c4f23760acc38383b9899e052a04ec767217a451a039c09d0e4601cc1dc800f0cb2313c2bc8f3c8cb3196403983b9001e04ec39191bb0c5a443c8cc87d90e8620948a18aa3096a1abc4df84432245209629d872b022e148a32cc0730772003c09d872323760274306862f213618b488791990ab63cf4627855f0ace44ec3be818305d6450c590853b21fe1cac19a811d02420fc417f8afc85d739641d082c70e8a329435882ea87731c8c8dd809d077244ec32c855b0abe3cf46274659877244ec39184a3013a2fd423c8c4f0aee3cf223cd199191245f21dcc6c509461c8c8dd809d0c5a443c03991990efa435c62783b90fb21d1c1d191430a761cac08b852508ce38621dcc4dd0e4646ec2ad8e1908f21244798859e813b) (ReplayFast.packedGroup 6 0x129639f88c30e8911c6756815887730dd456442ef85423eba14ec7610a160a743b6856f0d961b24373800f0b4e055454a429d8ec21c7210ec99b123a36144a742078a6a214a0b4c9150176264a0a5cc8907b901c63648037853a1d42017c723006e45bc0388c4f00a605a487b8af10ce623e445e814b1fda2b9c1c8802f04b643fa017c723006e45bc0b490f7005e443c0bec643074905a689180db005e443c391803722de190c029867100e2143c0b4877709ca2bb4390870d0e06087475286da82d31c8c0a58fed00e2313c8dd8535184244ea038c723006e45bc3af802f182a443a01bc02f02963fb457e8053181e2b9c8cc8723040e46ec238803721363c348268071224614d428e8a8f09d613b43888261165201543e288331006351c1fd89eb082e06646d28673156612c435c4071a33201ac036806f228500de39191bb006e44ec298847115ce46640b4817d05de15842ae914300da01c4510417d82963fb43918207189e46ec01b913b0a622c7c87f816921ee0c0c0be802f221e010485a864716a60ec400784db085e118a177c14b0e4646ec01b913b0a621cac7d98335065a03fc291417d806e44ec0b4817d21ed05a639191bb0a62052c7f68b950ac205a20bec02f0a22443a0b4c723237614c4238814b1fda00bc573919902e62e542ae914300da162c7828dc4806f00bc88785090e46081c627802f221e191c3b284e5186615cc33887030d92003c82586a702962bf40298c0f0b4e05940be818100d243dc0b4846508b600dc210871101d20bbc2fc420782963fb4017910f15fa014c6078723040e18343238e3d2376426c51f86ff1779081e017910f0cb244ec272814b1fda2bf40298c0f0ce20ee484d8f0d08e238f45de8395003e1d141e486a7040d11e61ca8c8687732bf40a58fed1d3e014c6078ae723320ee430789bf11e23dd433d827d18be2f441ca84711652450c70087ab095e410454c447182963fb47769122877307f457e8053181e38f41dc8afd02963fb474f8ae72332416c7778ecd13de450c3f6843b803e13da1dcc14b1fdd0a1626486da805f00bc3918c4f02963fb4142839519c10a1657e814b1fda1c8c10f916f005e313c74f843900a645646078bdd209a46648a1804906a21cac29d85451a963faa017c28522761d94391843900a6087c8b7915902963fb457e8c0f233215bc770874d005e34a41c286a7001e3bbc2f785f1027610940f49142850b1c8c8dd843900a6087c8b7915902963fb457e8c0f15ce14c4395904d1a820d44510814b1fda1c8c10f916f0872014c8ac853115fa303c8cc8597172a134c2b09143050a10ec89142858bea0a2c2f74233872a453a10fc21f046643fc0a58fed069a43dc37b912284670a14285912304662dd41828b92850b297411940f98ebe400469480f884671c8c8dd91230a6a2bf410f90f72332426c01c814b1fda35644fb8053181e26fc21c8afb1cf62dc47b484250ca2450c29081490a4d087e39191bb02963fb4289821f21fe2b843af8777189e2f6c89d421f80a62bc40a58fed043e172459e421f95fa014c5788611181e173c0dc9149213505a603284e30936381a0a5c72300ee45bc0a59123060246ec29a8b9282971c8c03b916f0296328c627414ba2461c8c03b916f237614d404d8afd0e7e052c89d81690c86443c4fb8c5f137d05a6391807722de46ec04d87790ce21d0c35383b90e05052e87f872300ee45bc252814b222229620a5d09b0e4601dc8b78e552246014c3bc867121ee010c438910f0c861394576851517421c0c64e86da81371c8c03b916f0ab6052c62791232376157c29a913b1caa2e8471c910f21fe296404d909b10e243da0a5c72300ee328c8b7407780ee0a140a5912280ef2bf414291750e46087c89d910f00ee19cc0b48233189e11c45fa847888e31c8c10f913b23a208ce10f8285221e2bf48ba913b0e4601dc33981690cfe46643b391bb0466156c2b08843194a36d42c3914d0d921d4c1c281e9194108ce029821f22760a14629872b066a1d9c38986710b0a160c0b284cf104a210c83b858723421b24325870282d344ec57e8053181e109426985ef096e314c2c1407780a6303c57e828522ea1c8c10f913b221e413457389bf0cf646ec298872b046605a403b855d1d2d08ce4df8afd050a45d43564169937e2bf414291750e46087c89d910f237614c4395867b00a6303c8268ae7046605a42c242338e46087c89d8285221e2bf48ba8233189e46648dd87670ab6158442191431b6a3292119c9bf0cf623c457e8053181e2b9c8cc8bdd1eea2d8c57f8c5f04fa2dec14484231c0228b46da8232850b087c89d8afd00a6303c3918439097a313c46f860f137e22d447890bf02de317c13e855f0aca2efc87b8cd705120a1454c84710cc5335e8cc9143100215147234bbf843e44ec39184bd189e2bf446f860f137e317c2b2816f00a63c348cc803121fe456c6488e59227d237e25e8723189e2bf40298c0f209a237c4df8b6314f70bb413e48df843e44ec39184bd189e2bf40b7843915ce4664339867f11f2237c00f89f10a8a047439548df99b205bc46f856513e220042a2881520a9237e5fa8dc50b1112f6338876711be12f44218ca5043e44ec39191bb0a622eec87f85870d9240bc3a9912307a62e4a2c3c7670b0e2bf246fc4bd0ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd04104809501221aec30181d9041d2196476882f9a8214c4474471591da13dc6a042098e2a082447e47158c42392c47042098e2a24044248209068207f46f4915f231d0826025804d00d601b4037804909a2452c46a882f03b206e404a8091041120be1a08de889a31a14268481fa1f21a342eb8fc70cc6123a38ac34103fa1c543ac8773120a23743d5c09501260e441e447158d761a1c33486670e0a1c0c465828f091a0af4347ca5f1539152e1338c348683183404a8091041e07643068091012e1aec316860b1a862382199c8650b090c9617f90e8835f06bc29d85390f4106be395872706a219f43d0417d8e2a06bc4dd817d028a396c4d0833314ba25520d7c50f02fa28dc0d741d586161de415d864514921b7411481a503a906be3d5899102fa255418289a11376211c32282e7118d000e00c87a1105e2ca405a871100063592091c2d108b229041a0831f0afa0d0c16082dd143e24f40d7833f117e232400c88fb1cc61cac24581230f1a374c40f83251816152c2dc8dd886830d040fe868e86830d0c1a0872a94830d0c395834114821a3e16088fb143e00641a1872b1cc6122c3474a41943e398c12f83430e56122c00c88fb117e0d045208dd2909f062c87484dd0f321c2c3cd803b109d290673182c10e220e6c32b90388d1f170c38844698ed21b342ba43258686398c192872a88b323ec1a182c11cc61cac338848b08d2116433d8a4105ba0d048cd805510621a3c57388ad0a3a22a2573c2c1064a264c05a8b570e211a3e33d848b1e910c9624588fb06860b04192871088d31a3c1a1872b1cc6122c47d82c10e2229041a084691b86374c32b8f168d1f0d0c39587230d1d0c962dd867b0649277e3b2871c908b230443f89de88b329641608459108a26fc45f8937184a18bc530c50300b9211652c87650d7a15d66fb83ad0ae911661a18a6114b21d9442283af075a003c2b980fd09ba1b241eb87030b4a169c22c85de908b29643b2872315ce42a47e987530d9221142ef85d90eca060c8ec86e90dce3e1c8ed85a495cf15bc52c4ac98c763aca559c723152b4694395432599d6195c66083248b87097c79f85c294eb14744d04a09a2c62822530c1ad180d296639191a5177528b61608c7491f723ec4724a218c5e3aca47dc8df1775170e2e18ddc91bf14d447443f585661df40c590e907ea00ec7a048c39a8e13c216ac2d509d9210e6988e050e4e210c2e048719dca020a098c5610261214e2d882cc90870b0c71084ea90671e343ce87cb0f120fec6a34825823a048407547b38cf2323a38dc6850bb21c6c2eb44df89be106c232471b914e106c230463d8c7a29d2331d0f90d1a3f1c2eb8cf90836022c481846082fb05f433189550e3618f41d287150e3605f43318955151205144ec8c8d134218f487684ed09d602bc2018d2109c23e443b6c1c70105198e38d8663151225fa331c14513b21c543b6417d8e2a05f44aa871b0cc626ec4238b1f12fe146c71a47ab92fe05144ec876d991a2c7a0bec17d028a21244ec417d8e2a1c6c4e289cd0b5605f44dd89a1135e2d3c27e828713b23a8428e89d3066a056238dc9a10e361c540a289d9191a1db43d5897f163e255431b83a48f572fb438d476d8e2a05146468b9e8e371c6c38a88fa8e371c540a28c8d13b22684869871b0c6e1d8687180828e372e7c4d0471982e603a238ac9a1028a27644d785350a163aec5128b9e8d73060c540415b82b6043a331c14513b1118623086688cb3019c24f91448bd7020c3008603086a3fda2cbc39502ce3d1a2c3c9710a6225f2297c6250bad13de2858b7489a31aec33444bd8816173a258c5bf190a183c54989cc88d30d4c6d78e0887bf28fc4008e891bc50db62ae852f09a2160a11cc92506da25341ef8953128e08e44aa88c3096227d427b89488473251c1ef8953124a08e44a8836d129a250423486a7114624fc3ac84a58e9a1d3c1d8827888d3185c0f1890b1282235442c8899128a2dc42fb8c5d0e1e16d42f582f3019e0e141c687851e3e28b43d9894887bf249411c836d129a242c4a3894107be156c2528ad912a90f7e4a883df01a2033c4a0861703c6235442c889908d23bbc179870f059217d45b884b5128a3b6429a81571aa203748e24469870a230c3aa86a7175e464c4a743df9282185c0f182f905ee0e14461870f094a31845b8436d9216250449288d510b222644a3836d12a60f7c4aa88c31e1e3c6456c8bdb147e2a5c7778ed90ab6252425e80cb05ea0be416581df0f3e27743e589ef0f0a041c29c84690a4d12f646a88591132477425e43df928e0db44a983df0a2b3f5428e894487bf2504485894706da254c252890b1c4a249446a885911321b0c3aa89fb070a003c76c83df03ea064c6aa84bd928a081c4a143df8dae0f7a257c2f903b21b3a252c55b0ade25242988b94806f15cc01b436d928e12bc4aa84a509621a9c4a4836d129625044aa88c30bc6235444c8a3f097a0a2c58c8c1d09ef32a45cc44bd929246c4530436d8ee201fc1b681d9236224fa258cbdb128112be5f486c30eb22abc541857905323a1c47b894f127e01fc862894a847308e42578d97129112be4a08239128e0c4431b87190ebe2f6c4aa4239928e2514188894b095e250c20882390a162cac4a442398e361ddc3af8145047112be188850f0e29) (ReplayFast.packedGroup 6 0x1a1c5118951145a2722024c6471d6500fe0a289aa802b00cc00a8d9f007d00ce01988fd143e0824468803311fa012418288d500ee22fa024c0490dde23b2024c04900661ddc47e4049806623f4035806d009601bc024804d0412234438f8c4b11c2452c47288e9187223b4285886c80ef00cc47e820911a201dc2858e5a80ef0824468803311fa191472d877911fe143c543804503a900ce03b820911a2012c026806b00da01bc02480912296024c3078032812701dc10488d103b2012c026806b00da01bc0248095229a024c5b18033806623d2049c0950286241411388dd20b60e1411086c30125088603b90fb066a0882113c90500960134035806d00de0124048914b00ee07643b38af307562c5c5d683988287012c026806b00da01bc0248091229645342d68b4f11b10256025804d00d601b403780490122452c03b81d9012a2c5c1cc86a70286237411388d919aa328448283850ece1d3a113c14311ba012c026806b00da01bc0248091229601dc0ec8095162e0e64353908d04122344113838521960bcc63d82bf06c2235419881292165089e025804d00d601b403780490122452c03b81d9012a2c5c1cc86a702862374846822706c227ca113c077012a0886846832a828701dc0ec8095211a298c87d905b11b20cd41c2832a812b0824468862f1a062f6403b409380ee082446881f103b202540498143070a0f2465088dd075623620a1c0771e9e1d52048c09111c903ae3948b230e890246048820911a218ec07588dd0efa0aec55b88e9112e24040ab851d015e0cd47d2906d11aa02ec46640eb80ee076453187ab07690246476809111ba1eac474890520b60e141108cbc812323b40488773105d02464768091105d025e0e1808281230824468863b0d2e39bc5e48a5f0e6d01de04888cd044e1bbc476807711c2082446888e5089623c47a886a70eae16243a289048123089c03b88e1041223440488093012e239422588f1028603ac21080bb088a3d5c46a4589870a082446885c511ba0e441c383b5920a00dc46c422780d601b4025806f0092013458b86ef11da21941da8905006e23642c48385070e089c46e45898dde23b41da890520b623741138d4502310ed637788ed04122344037806d00d60134024804b0f5623743be8227070a09f447c87450d4e3acc34283b52295089e03b80910dde23b410488d10126171415d88cd008a03ac11382fd0b122352432c06b00da012c0378049009a2c5c03b88e10c2a379c10488d111ca104431d88f08ddf025c049858b11ca14b447443b580ee238422588e480ef08244688077146623d2097c64709ca30cc2b9883706de0aec364800f03063e1c01d85a480ef01dc46e812f0f5623a4482809501260f241c288ed1fa20886520855b1d1e2402097c8dd025e1eac482412f91ba0824468864709ca04bc48087711e3e30cc01b83b50ae605542848bd6806f1d943778c370d9200da097c09501260f2464d8385072223644828765186e3c6a03bc07711b2082446880910126025c25588cd044224041b18773025e239447680eb0b1602ec2958abb11a9088611088d50412234425588cd0122024c463458981762392255c2bb1491088610488d10576191c03b88d900de01b4035804d0092012c52a82fd2296088430781ad142e19c41b7886480ef08244688093012e12ac480864700ee1df43b388ed120a16242af88e880ef082446882bb00de01b4035804d0092012c09188d505fa295c110914b035a183c50b867100ee3acc35386bd13ca2412255c7730956297c1bb820911a2191c15d8ab5225512ae10488d1159a24143ae8647057612ac57b811907e52b361cd82c713ca32842f4871095430dbc097869d14bd29261848b408897024404b8411089529062988d4091f7127c5e2874491bf138c3be90a3075e15cc00785a5093e40ba04dc77d05761d143a18385159a43c41f78183066a1b04394809b0e2b18ec55b42ed8ab6411a104c2ed11fa01ac036804b00de01240268209162e185c04a8091209d0bb650f82ed11ba1de4049871511aa2a244708d23119a373c472471585da23743bc8aa11c721c52176c06b00da012c0378049009a082458b90fb20b60cf446c839101f22412104c2ed11be23f410481ad00960134035806d00de0124520914a91bf012c026806b00da01bc02482ed229608240d68d3f0c3e238437e814511da20be417890085db0bb447e862514b60bb447e814512021c5422788d5028a24045fd88bf917e2372176c2ed11c2188410481ad1a7d0bb60fe82090866189c63b86070d8e01f2104c04b00de0134036804900d608248a682ed11aa23ec47e8a49120239144788ca70ce2292448088e511be1c9a524c2ed11aa23ec47e804b00de0134036804900d633f48a581b91483187469f48fb91f6287e0a2890091f70bb446a8091012622fc46e862b0ef223fc46688c7a26e239245fc34d21f50bb617688fd028a212448042ed85da240445f80af11ca055c47442ed917e02bc025806f009a01b4024806b0412453404a80910126231c8a5861d0b5a083c07588cd11f60b8c17f88dd05da416a47dc33506e643ec46e48c7815e024404980eb119a031454685df0bb2100c30686271bcd22fe45f89011cd20ba446e833521f522fe10482e9066a1ca43388ca7005d0d0601787268413)) (q (ReplayFast.packedGroup 6 0x9c0198e888f0b009c0198d0e8f0300cc785475b804e00cc5da4059806601623abc033004e3b7a34ac033004e1a5239ac0271c751c7e013803310f11c66013803313d11be6019802710e912a601384a88ddf00cc70046ed8066340236cc0331b051b5601380331a651a8e0198d768cdb009c0198d6a8c93009c59d4627804e00cc6a845f9804e363a2c4c027006632ca270c0270f15129e013878488bf009c3c4444b804e1e0220fc027006627721fac02700661ea21f6c033004e20021eec02700661e3a1dac02700661e7a03cc027006601e21b8c0330f190bee01987a080ab00cc02a42f780661e72123c03313dd08860198b2883ab00cc01383dc839700cc4ff41c586ba31920bfcd530e4d04468b68cef1265014e0298726821f270c4cf9179236e173a077c51708bd02561b48e131fc101b6163896680d73f0c4e64031806227944af403196f627944ae402985fe02440188439012a00a419a8da306ba11f403585bf083601dc01391a50e5626b4441899f137225a44e58ccf058e35fc38884eb00da16dc050800a80d70cd428884e100d610cc3168e4b08b6100c4138d550d4e22ac06b85070ab61d0c6428f7680d74694395806b01db272c8c889c280db1cac17b893b03c6272a014c1c500ca025401882ff01b6020c17182e5038e069c036802902fe03b40878421086610bc198800f03aa0eb43aa81cb0daa3f2a014c1a700ca03bc01483af01ae3194088816280531d9c694802881df06940d3819300ca091c087833101de10cc7a240ef8a22036c11081d50842141c077841f094e1a247ce42478a22036c06b8c650a0e108421981d480db020c0d281a70326036c17d806d048e058463283f107da1be43768d550cd20882123c193021e0cc412342fb8106064c06d817f021e0cc4123806d80da09e2123c57b0986132c7fc866f0441071617f808305c6071479142219e1a3ac40a18c4f191a2f7a0eac033004e3c3458781cb058e27945e1839b02863a0425b80051965072e4b18961110a249a0a1c033004e0b1c4f28bc307362ffc72c8e81096e32cc03c80a70fd21c4461f832704a63582076c5110a0e03b4172409586e60252095c76705fe29c41d58143025605fc087414386ba28d204ac77310c63f82049c321064e045c6bd40918a2e062c70b84e51a9e0fd48c1402b831644ca014d0a9001d009e1b888c9004e228401580290285009e04888b5012a225445480931172009c22288a4805b0aec31781ca804f08844608027005a091a048c02906e2232401582fb113a025444a8a550121025611088c106e223240ea88a1012a187445a8621114a024c45c8e531a19075604a860d0442230431088a50c3a22d40fe88a9076a224404988b91886009c01480e703aa10cc68680af1132181c363807d1f190ed604a860d0442230431088a50c3a22d40488c43224e3c8a04ac027005608341b888c900520bec3fd82f911320e440d6889d11420d74013802905d237ec04a437191520884460802b004e00a41b888950fe222641da844b114a188410681ad09d613b417b8403082202bc16388b5113a177c28f82e90ce2300c462444b8126209c45c43718122024c45c8371088b18d421989da86e322a41da88a506e213aa1dac8ad012622e4295852d0a6a22c4462856f0eb63c7c39a86d9155e418c007849902aa16921b8c0931172100c2088bd51169091e30d8d568443024c45c8027005a088445a8247197e22941b888950c3e355c454437186e2224404988b9048e009c01491971132376c4544371848e00ac0148ba90ff62262123c75f0ef2232445088ad0eee2f6c4584221812622e4227809083ab02ec6cd40938442024c0ea8247116a184430988a50c922252123c2210126075430688a9004e00a431e8717114a144c30c8891112a3d946ed8898844f1d3c3a68f7f04f108861108891118200ac0168c0d116a00ac01481d50c1a185c3fd889522e62262110c8c1044e228412382211161091e01380290e31088646082211192091c7704227812608844648227117a16cc0158029048e0dc413c8c37013222721b8c2211192024c015802d0ea61a9c2fc4247805600a41c282f8844f1af45b681190e9d0886110822711290886016802b181a22d401482f90ff60e441108898844f185c049802b004e00b41078a99156217dc15288bd116a1a9c34287050e1218e445284cf08910886450820985fa294404fc63b039a0dc450a40938fe2226404988c1005600b404f88c5181a22d40ea86171012225204fc093118200ac0168c0d116a22a404f81d5805600a4768904c813f22b429a809311821fc444c860d0c2e22540e684eb013e1c9a04ac0af01ce2242049c0930ebe1de445088c9005246aa049c093116a00ac01688991562184430988a51c562252049c1d5012a024c015802d0c6e2a6445e86851a72333445386690cda1afc67c41d58ebe232204ac0950eee22c20a1c39105f1025631b802700520e944488d4d06021c6445040938fe244c444c40918fe2226203bc6270866181c86385dc80df0fec63587d7082e19cc239406d875a1d9c883406b92b625a428e895c809b272c6ae906a8097013402586870ee61cdc35d86870cce1dcc5028a5e809b1a1c3b98a23028a270439a8a3d0d46297c31d8491048d012e34387730e6e05141b189670ee6) (q (ReplayFast.packedGroup 6 0x18dc52d89210e9a28e44a9899f234a2c923a6c6370c7f296c8e185798af2143c31f8c048c8b0a5c8c7463f8c8615e63af85790d921b2c00782790ea20ecc27e8ca309ea272c4be829d234a267c451893b0c7e46dc2754579994613d44e5875f053a281c694874f094a09e4149910d0c8a429a27ac75f0c561b0c53c84f5140e34a42bc84fb22d518fe31f90f31242267c14e89b900e644c466889528e271a6487546fd816a02f445e46b987da2342280c751171a1d32218c2bb0c5e3852141c2fb0fe50816218885484070a0c4d78395003e080c3a3874507920f1c392814d0d4e0be417a81d9040a078c0ff870f134e173403f89a484070e5476c886b1dda096c3a3814d003e10241b887b7040513de6aa89a684070f2417c82f504060b2c27680e9017d10262a38727060f1224275428380e626ac776857d135e21ac141856b0f3e20a441182a71d3e0e4c3ea8807134e3b643a283c900aa1a9c0bb85471aaa1c9c4c184850c423652141cad9135d09b645083c883af0d3c782872880e7075c497826d128e0a0c4b88073134a06e40a28b3d13590a0e651821e84db087c651897104da13f40a289ad043e1d7c14e89a3169a2ea448a426d843e01c63af831b186e09e4038421f8e26268c51481d70506087c19a8307128e075c497807317ce269210fc307128e239c4d68713134605f40eb892f00e62694280821f0ce22eac4d3862b199609b210fc17d11ce26b418389470a02087c20484f7074e31c2204c17d11ce26b418389470a021c4c4d18777043e1b0435d83a90306269c1f982a5081113de183817d11ce26b44a385010e26268c3bb83eb054a102427b89a688130c1c4a381d7125e1c4c4d186fd00e626940dc8e2c87d73df426e84e30d72003a183c21f00e6075c1f5830702b205f41f5807303ae1c4c4d1821f0602457418389a5125e0d941b38ead0eee28a463684e3134e142c7038ef911f6124435382bd048619aa1f5c71313461ddc1f5430186020d7459b8e370811087e4d48713134605f410f8a29134d1bf60eb892f00e6269430f861313061bf44d34713807e264a280c97110d6457412d421f83ae24bc0398bb7134900fe389803f02fa26b42be91a500e626940eb892f10d6087c4b88b1f128e14044d385ab0c262aa40f08d150f55087e2be89ad234a075c03989a515121de44c18d2304da14044d3828308a60d740ac821e89ef1de40eb80730c5623fc13641d78e2600fc0eb91a5053a05f44d6886b0c8a1ddc5c0894709ee396c3d489708aef064c22541d783ae264a185c351048d075e0eb89151c5e1de44b8864511ce26b40eb8915163e0e944a341d783ae239c4d641d783ae251c1858e2b13050c2e0eb894700e626944358a370dba44b45aa89710eee05f44d389a308a619fc30885ab1a2a05cc2088ed31ada13cc05c82211d3e0fb20ebc0bb00e626940eb8d251305075e38988f918a20c2c395834d12e101ce03981d70ef225c20ebc07303ae1d7c0be41d7877645740eb844f128e359c3a2825183b21a9c03f41d78c6e09440eb892f134e0e94618425191ce1cfc48a89ad132621044a38ec9134e1db41dd8ccd22ba09f44d441d78e7e18fc2bb81d704a2251c18281cd1202011476490e6920318fc87942518c7e43cc4c988e704a226b22bbc8e7135a21ac2bb87a9128d15de31f8305173901ce389803f0c6e01cc4b8857702fa26b448089470c7a1d82480c86b0f5115de0398971053a15dc0a289ad00e20cf454a407189fa4004038874c91fb18dc7c04577853a18dc31e82790aee1b2c88482932219189622588d080e701cc31248e78e2600fa312c63d0e26239c31289a691cf26ac47e88cf11cd23f61868d1e91f300fc4d648e793562a1c4c1892f0c32078c0be8cf7035a2d8c66689a88c4b26ac31e862514ee3ba41868947057e24544c988e7142520f61ee883c91eb2284110422d94be40a210cc22f045a0862478c05510051c5e38b847291db022c3648f148faf0fb465747178fae107a34dc7170eee30148e1426b80c61a6c1358a1491d30f2412c805891cb06d41a98bb090f7221c43b86a910f5238612e88dd824a1a8a46cc67507fd2356036871091a319ec33c8220919b071c6fd48c982e205ac0848220918f117c1fa48c589c21f2a1a5c34b22d123066418998917f083410782570559219629185211786219245ec44b044122e62088a190b96097c41741af87da0882013c027167d00ce01981ae8007009c0198002908b00cc42245c38066170a45ac0331ba5210e0138033108522c60198cb09067009c0198832915b009c0198cfe8f6700cc3d948a9804e00cc749488b804e00cc44543df804e00cc1ef414b804e00cc0a548a5804e00cc78842198066009c10c48a18066009c7e0489d8066009c4f84899804e00cc7734021804e00cc0104895806636da448c0270066423a442c033004e359243cc0270066469a103c0270066081a43ac027006627aa436c02700663882432c03323590ffe01983fe804b009c0198024905f00cc7e748098066009c849400b804e002a400c03319e91fc601991208f57009c019912e8f5300cc0139116859f009c16747a1806639ca156c02705591e7e01980271a951e76019802720a51e3e019802716310e5e0198027072d1e3601380331981096e019802704b51e2e0138e328f13) (ReplayFast.packedGroup 6 0x2b2c0aa818911ee2baa3dfc3f505961efc06a4823922a25741cd82c71cba22a21f1c2bf05ba02343c383e305ee028445b48078722390456c47d78c66146a3eac2b9150118f615f8d3a8853031450a42d988d614cc29041858612294a01dc18505b200ec74242d980761a9c39f837314be0d8c6c984970a9e40fc7c28a2705762c420c2c7730d4e1cfc21486a9030a1cf452f87d505761c2426784e31352289c16c855f1e85061621486a90ee61cfc55a818506ee0b643bc88390c7a3fea214d081028a35bc3b9873f08523fec3ea8a5f00d21cf43388697217e303c614886312991f563b9873f0d3a1cf41b983631b2640fc5888a2703161e462868de088531dcc15d83090852426452f42d98e7e289c3b982d91ff61e441c28a6f13510b660a28d6f0e7e1dcc0fe87d50d3a1cf41b983631b260b6481f47d5a1021dcc52f80690e7a19c434b90bf181e30a4431894e8c7b05146b786a70e7e062c28687c3218218f46f0822d0ce21a5c85f8c0f0f0518f60c587730a9e30d46838a5f05720bfc1f9863d1b251f0e2728e170f573e4c61a4779857641b23b6ccd503b6050a399c4111f2900ee39f8ab50aa2289c34b90bf0e661aa44d3855f00762ccc5d38f288e67266c34a89a88e3f183c7668061142d1b7e3be863b05764554759465b9ffe24d2321cc1715b10ef62a183bc8c7b0e144694633853a18c60be804d0be725bc43387a88af3088428cca3f1bd60fb217acb1f12dd07e64a780bb1239036605082f4809b03646cb818701b238e4026850b01b1013628c80d903f21374007813b030e0364514829d00e614d43bb884d0dba1c8c0be8ebd0a3a0d0419a826102b213f4708804d1f3e3f6c19e8347152e19f435a8861035d07e628c818701b228a43bb884d03f2054e2bc80890ae2169c0a98faa8af3003c2b6818c8a3301cc29a80870a321b041a0451980e614d4043808b04820d0227ac66919ce1c22252c00f09ba15b4815430d8822187c622423f860e22d20c3c0d903f215f40c342278a3232da0fccebb01b107de0fb81f9047e0a7c620421d810609148948669053e07e20f2c01b002e13c206cc03f0ebe305401f821d0ebe13d406c8071175213f411381e515ba1af413c874f070a4404252830d123512961638579169e36242d58974844f036429f8341007e01c427e875f043a2ea427a80d9119e089c48d8fe3061b36244bb42278c6e0874467803f0ebe2ea403884fd225a01cc06c853f044e06b45e985dc844f0c341138911169a25b2186c909169a24a2113c61903c6083456b80391159087627a803f044e08744a6875f0c6e01c460a8b99061a28bc4a7421d807e17cc6fc81e5094a01c427e821d0b66302a2f9c227007e036429f87230be601c42898b1f19f5129611384f5007e129415f89771abe23f448d44a589ea00fc6fc891b1b0a01c427e42278c6213d401f80d90a7e2d243af8c0f03ca1af425282271faa19c43964631807e036429f894b0ebe3054399452f91e2105a27ac4f5007d0c3634290e0855f0abc0074291928602ec488403f81b200fc06c817d0abe0a4429f852f09d6100c88f8feb119e113c186865b18be1f0a297c0d9052214fc631867117a614ba1d2c0a3022a041a197c8a7065d0a461d28073052205f406c855f0e861a9c29f86310a421c9c23386710ccd18c686089f71ee90a4606c8631074a14fc3bc862b0e4e0d043388a370d7637a43818291097207d40d4866a8c630e9406c803f02fa14fc2af900713ee2f6c4b6450f817622b21d2c50f153603641d2817d00e6157c623855f1fd6106e88c8082874b0e94318863d0866343430386df0bf50e9631880d90866340c039802f18c50c165288bd50836368a06cc71f058e13f406c8643173a18cc4a483051262143c6028ec913660e943b689b121a2056477c83670d4e31ec041476d81b2190c2878c050c662524764817d151225cc1c887210d0a289c3a247218eda176238fc0d90c86143c602863312923b245ce83051d9e05f45448b4b12e518ce06c86430a1e30140be8a890d35113e3bc8d1e81b3113c5f680d8889f03642278949119e18ca227c073003a245a06cc973089e03644a4469b92e621bc3d4444f8c66113c4d9869b225a03e486e469b8c6625cc0be863713660e9448b8b750b7e26144379131126200e46ac83911b921c9c39582610c7f09f445a463396ea46f22bccc751231146e0a2807b80f63aec31985791372474c8d2899f00f6276459289210e8e146c6e8463380f6143c321895317f218fa087ca3f0fb2107a03dc10f0a1601ec187c9c3131e087e4cf91a513ed043e319821f021e0c3c49d410f843e01ec4c789c30c3e1a6c0dc871f12fa043c3158de903b20afc2bc8b4b13b11c7e10f8633061a1de431587208d37254c2bc8ec9043f18cc10f893b133e01ec4e1898f13ee43948d2421f933e01ec31991b703fa3dcc2bc821f13b22b843bc877712fa2f6c4dc463380f6267c8db898f138615e449087ab12fa18cc4e5821f0faa0b2c34d80391af2008c6ac8dbb0e3d1a6e319869b12a6297449d469b857e1f52319c5790c663b244a9463392421eac4cf807b1386207449d86330d351f5603d89c318ea272a3d5c99f00f6270c72d8bf9127620744a9475195461f5a3a6c78b0b9d01ee31b8a5b137215e44ec874d0a2601ec8e0897c8e9b)))) (q (q (ReplayFast.packedGroup 6 0x164437d83f287a70f3c3be80fd00e626ac04d89470f561cf43388687156a26a40c485ad07e60aec614892e879f1df404d8947066a0d8c52f895d09c61a7438482bb075f22cc49742f18efa0bc452f854f09c61a742d283e10e110bc63be82f106ea2ad437d8c8086eb138c3be8cf1045a1c042cd42f18efa1eac39e8da715690ad63ba8551186a153c1ba82b481fb03f44d783850136251c2be8745057e3a0464588a885470e9c60c40fd85460eac1d783ad0ae6257400782f10ed2137407e870b0f561bcc83442f18136251c22c89ac85470a8c149809b128e137438086fb001e33c41d480e913590a8e15182930ae6156c1c282f0864b32a44d642f18e8e26ba151c3d707a60f6404d8947077621ac2d385a50da614ac4d6899305461c9c775867110861c0c4d2862301cd0a8e1d580e98246257204dc77d00e626ac04d89af01d224bc15189a70c2e078c178856f0ea63f4c3538baf13510bc61c283ab19422572151c0e90efa026c4d7862708d21b0c281812f05460acc2b990d707a60f3c1eb82e30b4a01f4295807f00a50a8e04d89af0a0604bc23489a90d861df4313857d095e1c2c31686231306269408dc5ad023504be3be84dd09c6003c6d190a9075a0acc7eb40e9813626bc0748575134d03a63be809b135e04bc4c182bb0c4e01cc4d5857d0c2a08244d285ab02361af407482f109ba0464085411b80e626ac4d28b5110d626a4017834116d61e6476140e980e626ac313877d013626bc09789830c2a08244d285ab05fa0aec35e8f7d05e22e8c17140ad934a183c4d3409b8efa01cc4d580ad0d4e1d144f2838512ba0d74085892f0136185c07489a70dc636fc455410b85760bf41f740e98c1a01cc4d5892f0c3a1c844d2409b815a1a9c4f2895d06ba189c3a283850efa026c497810b01d2060c48a82ff07e1026e17e809a81d302b4353874507421d0c2ad82a30efa15f4074898309ca042c0c1908482171b04455810a81d300e46dc879e815b0a8c3be862700e626ac16883bb0afa21ac27b811b05e20c9448a84b3063602b426784e513060114414892f0072334c2248421090e19c41f5901102ca16742c8904901d1121e3938729090e04943d0847584ba11d2056c62709ee15f4178832509660c6c48a877d07761c2c7be86710e4e1ca405689a514aa188c3428c1a8217269c5f989a8815b0494168886b09f206b412e87a106ae41443fa870f0b6216bc3e2844b0216033c7ec80ac89f3049403989ab10d6285c2e989a7090e18b431787a1130624bc23ac25916010bc619a8da30e52138c3388f7c8237046c15d8475008e0acc15c877d0afa1374271800f1b4601a40c184f9096604341d4832c82370acc8c1847513060aec49782a500e626ac31384f705461df41dd857d10d640ac48a8b010072345c0ec81df03c622a44d382f101d23cd403f8165023626942d28179036e14ac3e78727099b19f41234475857624bc15982b909ee1df427291830a1235542d389a70312060c5f98069001e26a423a842f099913de03984f713550a8e03989ab07461d1435382a309ef12bc15d892f0c42185c27b8982895f18343be807313561c2c1f48c491b46260c1928621008a20a449742a38c4e0e8c3a3814d0e8a1a9c09d8e8117fe0be4387895d03b21eec257800f074e090c15147bb80e626ac3a286a70afa21ac4d4827d134e355403f8983134a00bc1a08ec320a22dac3ccc78311c112be1d187470ab613748158915011605345ff895d06ba0be43a286a70efa12bc4d381e3125e0aec83783eb0d67062463644af81a212ba2bac769107e3a342ba86d7001d189e56989ac8bcb082449744b392ba208c1638e5881371a9c04d44a18b5638f444e43998a56128211bc2bb21d107fe01b89ae83a30b4458f81d112e20aec3be901115021e6400741d3954a0b2417941a382421e8206ec33705822cd41c38841165e0b745318ed7011a0f1400981ff0142037406a82ab0fc61f020cdc5b708bd039e4d382bf192a26bc15f8e591fba25c4775886b03a6079c073841f10aa34c431340e792e2074c11b886b00e626ac4d781a3125e0afc72c8fdd1dd638f40b78a970336268c1c280e70b8a245211bc2bf0bca1c420e9c86b00e626ac4d781a3125e0afc72c8fdd1dd61fec11b8ac10d66074c0b784b3073218544d18a99134a260c3be89a905761a1456f423787da107c1da822110aa1f043938d3109122fc406a41a3857e39647ee8eeb0246185c47281e317e6074c20f87bb10aa08dc69881a30c4d23e61b888b50ff21c9c1ac420189de3f3405f419b85e206843a38a970daa1e7a073c2bf0176409427680e70402066a17ac2f5133d239e17e82e691a7070c3148bb8919f0aec1f78acb1d66055445544958a7212522fccbf50b061c9c39585f9090a1e021d8c62314110ca61d983b1001e1b243438a01098619ac1948736916f34a461b800f04f24472134c6c30c46336a04ac3691fc202547d3812d034e09a2451cf1d047a0da45be8fe11e4202547d3830311b5073e34b8cfd0c46073c77e452f8c46329c36190968003001c000852e90c707a41c682f290ab215429c853510ce091a42ac86b1326151c1234841871e05041e345c3932615242a3886b0e22170c394419b8a92151c27782df05ba13a40cd83530f2f1e5c17b482989ba138c3be90791b46) (ReplayFast.packedGroup 6 0x34d208cc01105661dcc0018373010e3efc39c40858022021c00183ad010a1d741ba82950e9d021600883ad0842021421989a7064a16cc80585ef03c61a9c1598767125e012417e8ffd093209d2042c011011645c421b4011884202142178433134e0c942d98aff0bde26bc35380110ece04643a94085810a269c192842115fe26bc00887670a0102164c18257010606ac49782fd010906ae00180731356095c210864d0c4206ac17f89151a6a100c12589ad04f60ad68d2834084f7071c577424b85ce0ad44d241ab80e626ac326827b038e06ac1718ac704950b9e208899284af108403989ab06aa10d42ff84330bfa260c1d788f304ae24bc17e82e704f7269430d85ad04f63bec4d6427b80e626ac1b982e3035a2e0c4c94257930607640fe81f500e626ac310813b0006268c1dd830d122a345c01c8257054a11241408c7304f6133c3878eb50cc10c3603989ab0006268c17f8eab134a264c750830d088626b433884cf0ee61c0a1d7c0870bd5095e3108be11a2e00e412b844909a60ab21bac37314561d747df4355864a269c0ec842120150c9603989ab134e183c30b82eb8bca2692169c37315390ad60e38cfc840726a43c4874283ff41d444e41d1858e0e6c00189a3178615940c6ce590f1d05a63ac8a8281a3059c06880e4829f240c6534109805e3b72016c4e50a120632001c003128e00b431340fd8b5a2692016c02d12e2264c001894701fa0e447768109069e2a5c56c873f0afa21ac10184090442091c41087ed0ad601d421d4109878e1ca41e2872b1d9a215439a40fd805a25c44c9886b15a626b477681ff0812257419e8387058e3b5c12a8323108208840538108800700b44b880dd12ba0c940168971069a0afc4c98b1f0e5215242a38b911762097c00185c2816f12142448cd2815b1c142c78706813701cc4d5861d0c1e186c49789a71e66260a016c0b70136251c3be802d0ce21b8408d89ad01fa14ac0a785a51b4e060c0568c6d157a22ac4d28c0f0e520b4c2e6414f816e156c0a789af0d9615ca0a7cb85016d046e37086e30efa1a7455a8a5f0aa206241f985a505420584265800e81fb2ecc01640ad805a02dc03989ab0312060c55e88ab015900b607e852b0136251c08d802d1306139405b86a7208e145c83e855b0e8626ba08dc993164a245207ec0fd135a026c4a3812312ba00b44c184e50efa02dc353850903fe2a142cf40fd8136251c016898309ca1df407e873d212a0cd41b1891512ba358c4c940fd805a260c1b7892f09ca1df461a82b90e1a183431c862d134a269c2d58b73016d00b604d894700e626ac01689a50c3607444d385ab01fa24bc0dc8a19132503f601680fd135a26943be809b128e0ad439e833506c6257408d82c10b8a05a416e411b805a03f44d6877d134a0ad439e8363045a0aec05b82a1029e046c1e688df1f590ad604d89470a560ad44c98d271229053e01680fd135a26943be83d1029e1cf20e8c02d01fa26b44d2877d0136251c0a7873d045a0cd41b184e312ba3c9c1d7414f8a5627dc4c9411b8efa27b411640fd80e626ac4d2861b016e1a9c2be80fd135e1d0c0a789a70d76046a0a7c745029e186c2d58cd91c7a1e7a07ec0b70d861af44d381d1135100b63be80b700e626ac04d894701fa18343108615125e269c15d802d11561c344d682eb01d103f607e889713590cbe15d871485e32ffc72e80cf039503f607e89a90efa02dc353809b128e0eec2be886b03a2269c361862300ba26bc09d81830e86156c0918dab12ba0bac2d285a70e1a14ac15d87270e5624bc33c83551326091c3e781791b9e143448a4289857e39620e8c5b3016e1a9c04d89470afa048c4ae8baf0bde10940ff87430e8a053c144879e81fb16fc3be80b70d4e026c4a383bb10d619346e086bd0d8226b44d781830e86156c091895d07520bac2d2852b0e560cd41aa835311f20fcc62c847d0dd20ae40e885d8816f026c4a380fd05e226b41e780b71352048c1eb895c821b139431c8702816f0dd408689a701fa0f3c05b86df125e0bc44d6877d0136251c03989ab024625740ca89af0ea6435c7da85912021043607e83cf016e1b7c17889ad0efa026c4a3862300ba1c0c38284e3057201a4091895d021a0cbc653437585e226b407e877d079e02dc55e818907e61bec159867106ea1c9a05bc2f1135a15f44d283d3016e260c1f0811b823626a21f0c09b128e0bc44d680fd024625741e783d687b331f403443d798b2020a05bc3d3079e0bc44d6877d01fa026c4a3857d10d6139441b892f0372048c802895d13520f5c4d78d3d1cfa38141ec80b707e60a9410583e10ce2382c2e68c570e4e1c3c27488dc87c31c0c31681e3134d02de17889ad0136251c435818b0306245400780b70946091c7ee841e87b31df415990110d663df21ebc77d0ea6416486b43d380e626ac30d861d130620dc49743cf8136251c17889ad079e138c1af80e8879f0cd417889ad0136251c1e7867107a6269455e83611cc625721e9c2f1135a1df407e80731356026c4a3857d10d60f4c49785c5057620dc48a870b1306183431789a70b56382c5a887830e5a06ec35182bf18f10f4e03989ab0136251c30e81b91c150f3e19a82f1135a1df438483e105661cac1bac52b23061692178c2f1112e2692178c0fd05e21df41e783d306ea)) (q (ReplayFast.packedGroup 6 0x1114497424b935e03744a386710406000c4c9801112e2092c38785ad197217044d4852b234a2afc334909d12b909d6338847d0cfa26b46a48b7c8497000c4d1801112e2264c10180db01ba251c4d7886b195a1c44163805f0592257413a838d051a092c0b88a1b0a823f342c5840b094e12a2146c6710cfe26b41b48b7c84eb32b41e38ecd02e2092e17b886d0f6a0802101c193135a0cd44d782030a561d6439c4235846a024a101c0031346264c1258cad040509c63388b7c84972c2c4c94203802225c406e819301b621ac101805905ee1ed412580bf01423b5a125c4ed1325080e0088971032626b44d783390405064e001899316ea13ac0088971069e102c12581930105092e393867d1ca221d4276421193ee0ccc01e83c30421039e5f483b102d1037607389ad135e00444b880dd040725740a5c759116d046635e875906521d3a074c2c508bd039e3918003002225c48d28b1e8023039c4d380e9002239d44d740118022251c1448003134604644d68011128e052c648886b13520ef46d58247191207460ae8563083d05862b286b70e85052e0018119234a058407389a701d200444a38119135a000c091895d0296268c64889af10d63dac393872b1a5609841238289083d058607389a7023226b400186bb134611f42a18ec50e4e269433886231619052e1d58f5c81d304644d680e7134e00444a380e9049626ba074c119135a00444a380e9000604640e8813b0ab626b40088947134621ac0a589a902bb07543a1414b8296039c4d3862303a205840ae80110d0a3fc435d8e4b0cce123c53382710bc1052e0e88161023226b40088947134a052c091895d040640140dc89a917620cd41eb42038022251c08c89ad0246257407389a7125e080c57989ae840700444a38119135a000c091895d134a07440b0813b0ab6039c4d389a310d63b147028c910442080c15d862f17820d7c1eb414b934a156c0398003023226b407389a70022251c4d189ab10d6186c4c1812312ba2bcc4d787431c96052c4d441d18ab6000c0e889af0af6128c13a89a5000604644d68011128e268c43587470e860a347028ec51922091c644841e84eb000c0e8857b0996039c4d384352329074608c89ad0022251c09180e703a2269a125c12303a32bcc4ae411981ce269c001824b04ae04640458b668233039c4d3824b04ae26bc08c800304ea0a4c0b08bc303a22572149c0e7134e092c12b80030af610d4265919484eb039c4d3824b04ae01cc4d58011128e000c4d2877304ea26a42d682930af622ac14a892f0c3a06e461486712176173c1738982852b0aec317879a85271dcc07389a70496095c4d7811905260aec68c836317862572149c0e7134e092c12b8073135600444a38003125e0c7c614895d0ce231a213ac77301ce269c12582570022000c35d8e4b1c4e10c4261831f11d625741d4836307ad095e74582788497039c4d381ff135e04640018bc312ba1d1c1c281d08233039c4d3855b03fe26bc08c89a9132600444a380031346158c2b2886b057e396420f824b0b7616e480986d5094e02d47b1825d05b9092e0088b49128d07fe3ae8e8b155a440a08cc55b01ce269c08c875d180104660088947057e039c3268003134626bc08c856512ba0e6c0c6411986c6039c4d38011128e0afc1eb83850546471c36740e781ce26b408c81ff070a0eac4d7827d06f226a20ffc0e7135a046400181d18ee60d8c7f08f2911c5046608c89a50b5625740088c0b128d046604f80e7135a00444ae85e300060c7c08c89830c82198c3b9869705762c1c024915115720a8452f806918fe1cf208cc0110006257418f80e7135a10e408c89a90c7643d208ccced135d039e4c9809f0bc600444a383bb01cd021606787848023027c0ff831b0232269c042801105a20eec00189a3135e32240b787a707da26b400189a3132646945ad872b023b09843fa8815105a0d5c0288121023a074434041ff8232269c00189a312ba027c4d78c8902de04644d38085135a01cc4d58003134621ac6da85bd03fe0baa0e8c4f308220cca08cc01113521aec08c91710ece21f479288ea823300444d48085135a26bc2f181d112ba000c08c86710357469439341199c961aec43486690cce0914533809583ea0e02042c01105a626a2018c67b1b59004604289ad012a004416883bb013e26bc08c81ab0c46000c8ca86a70d8a1b1c303803106ba0a8c75b41ab87760b4404a8085135a04644d3820914d5046600189a319120ef4326886b134a0d045b58ec30a8a097411087a101fb1e244f2409f8ece027c13c86cb1ced027e3b38be4810b000c326808512ba0b1c38891cd01f9026e3b98a4e812b00443268003134601cc4d5860d064a02544d6809b125e18744c989a516b6465433885fb0c0d026e04d809f0c9a00441928095135a000c17e83050569027e30680731356260c02286210c3624bc4d282fd05762e9204dc60d00e626ac01489830c42186c49789a5013e37540e68428812b0c94001808512ba02543618d5b135d02565618324810b1dcc04a88e2802304644d68085135e000c008864d04ae108404d8aff134e1b1c03f82b481370c94363807f0136269208cc01102320e9c4ae82a105260e140018085135e022c12b842104fa269c3b9843300fe260c88689a50c1a18bc497876d05ce) (q (ReplayFast.packedGroup 6 0xc3388c6284330a345c5421784f21d2c6384215842a046635e87590d0e32ec5be8119042e297a08cc7591976086408c86bd02720df4133869284331a1c3ac86bd0e6e3a646a482178922199a10ac217013e085435e897d0b0e1c9c3388158842f069c04f8972842b027c0be81a7042a25dc4b9895712fa000c525897d068a069c4b9858702fa25d4430800318c619c433e8e9108ce0b1c42985270e2216bc3c6421592ea16ac0ffcb4f12ad069e3b2877a82fb1af40be81878116021c120417d8d7a1a14333815904f21d540be8cf9214905f635e87550d0a056404f90ac82b32ce40414145805e0742047c7650b4901ee27584ed017221b2026c03f10fe259c4e78105020201ca01fc215009a023c01f82d10776219c4ca814500f62dd40ac817d182e17e20acc09f011d01360478e39007f051403d804d007d054e12b81fe807f00fc27e8123128903e633082190cbd023e0a2807b009a023c01f84fd12de265462d8a8e811f283c28d804d011e1f5c4a2408f8a3601344b7803f09fa0a740be838b109230b2038c1a7049100fe047803f028a01ec026815300e203e46078839133224b477b899681f3085406f80f902b2146a07cc21501be25bc001899500e22f6c0be403f81f200fc10a80de807f03e40a9808f1b2e05140388a89007d03e66cb80f9030e054c047814500e200fe03d817d007e450207cc15301f1061e0a9818701f30514898807b009a26644a280f90c61061e5c781870006054c0478311050e3aec03d804d133626644ca80f90fc205f20c3c217115e061a10bc2170a35061e10e90df028a01ec8d2818720c908762898a24842f144c506804d02a6266480e892d1302054c02689990c32023c4cd80f916c605f20a9c153042b013428d415382a6085431586c3216e1d7c8008e8708fe09bc661870b098e085c302421582a625bc001817d14522f6c4ca415382a6051403d8a29234a05f460b8ec9011e266c5fe8997089e2e1410a415387561d8c541408f811e365c047851b009a054c06f81598c661ddc36e894482a7023c28d804d02a605644cc415b854636fa0acc6bb0eee18ac5938601052a180a0a9c08f0a36013449689970bc61ddc0ad86331d76251477c884d0d4e0564285847106ce1a242718e070e12054c147824e82b7023c28d804d0eee265c49683011d7625141138981122600e457c408f828a01ec0268293011e265c0ad876a811f18dc0a2807b009a09d406f82930bc61a1410e8c670e36023a14ac6451c5219ba149c14500f6013413a8999052605f460b841a85271b34882428d848621a433286d082b7051403d804d04ea037c1ae8b371f62236c198832b0252056a13ac071028a01ec026896f0c8605f2138c96f0a5a25ca127c49f092219aa125c13907050746631872912920d344b940dd9bd6043a053c4fd12cd02360be89d680e711bc23588bc8023091c75f4005869a2c7c39485450a8619ec12d824708f20e4c0e8400380e600448ae80730006268c0088971014e251c54b847910d60afc144808d083e001448a89930dda2c92002c073002225c405389470006268c15f808d05121d1454b834b08f221ac06d8589000a1b544c940a7802201cc8ae8003134600444b8807308f2037448a80a70e8e1d1454b824f049626b2127c01112e2000c4d1817300e621ac721834f07920a043ce8f031635092e00889710006268c0b982d10e460f241e38281114209643f587f5102a0d6c0288121024a162c6e684d681bb0b44039801101b6457406e8723002225c405380730006268c435899308f22b643a28a97049613b42a0857f0a7a23a4403424b83261ec406c80bf024245a206cc0a501b1064e3d183ed1a3a0a2c17c40dd802225c4039915d0006268c43589ad132646945ad84091ed63bbc06e872b069e2a5c01088b481bb26b400191a503261caa053c0dd002225c400189a3014e26b4039838b1ed62f4466f824b04061a9c00889710716000c4d1886b02e6361c1e4858b06720cec15288a1099e088426a8697130618e4383424b80e600444b880031346337c5e880dd1ed6264c1c5886b134a092c0b98d8707920ce419d88a119560882125c073000600444b889a307162f4406e8f6b04072a5c1638143000a162206ec01112e201cc1c58747002225c400189a301ba0ce41c5886b0aca158c2bf8bd107920a0420f86ed132503761c58e4119bd029e00189a3002225c4435833d0e52029c2458a8e80e7080c4d680dd128e01cc4d2800313264694395833509da02bc438420380e6269406e89470006268c008897110d6080c4ae824b066a352423e80a7858e0e1c76b832106460f1c1e2824f014e2322125cbc7135d080e06e894700e6269418e89ae80e701cc4c98003134600444b88203122a05cc06e8947135e21ac4d691a51dda075c393827500aa206c4fb833280e7000c4d1801112e2080c48a817301ba251c039833506d20f1c1c3895c80e726bc03989ab0496186c307861d1306269c49786c310562fa2125c9af04e203744a389af00061d645be8f1d1fc21a1c7d389a9035a2f32101c0031346264c06e8947135e080c125872f135a0a344ae875911450a3610189930496000c4d1828d002225c443582c7070e3b5c1e383c506460c840e98171014e093c09e8b5d11910a3603989ab0c36183c30e8983134e) (ReplayFast.packedGroup 6 0x19c42248623194e0c1436185d7232a084c25d8442842709ac38382131e7511260a3817d086e023433881199c1a188c65383050d86175c0e38c2f03ea465408c91610e0e110e2268b1488770da455f83310e2604b42aa443784ae06bc13781490e22193c3a141f18c521b1c0f882b10c0a1c1c6ff85d6886b28bc0c344318c4610a661e808287c3099c3d441af857e06a40a3817d035e19c456a41af857e06a403683e1035e000c1438429044e09bc2988b93042910a61b4831d85ca0b8c86d8330835f085413781af0a5a000a0d7c147063a02341f0817d04ae0a3433884eb08062f2c0d74425807e106e1468744863b0c7400180db04ce22b218ec14702fa089c1fb831d00d91026466808287ef0afc0d443d78c1a188c1eb43e1857e06a4036867107c22afc0a3817d057e06a41ae8871042a09bc113853f13f90fbe2af85f887c30afc0d486711096154a198c331210601c21ebcbf3030d0d6e3b98c68828f0f5c10a825706b6000c137852d011a157c33b867504ce13b4291811506e21f2c29085230ca2028c08381470e910d8e3b9836307a63c9c39e86c509cd0f5e1ad808d04de05241ad8bc301190f4e3b98a2087a315048eb43cf84ae06be13e818682d705c40b581ae879b0a341378a6f01190ec61908327112a040c20f435b8b7e095c14a87590b5a22dc155426981660c4a08cc6d7232a131c25d8f3d1c1a188c89388ec81db0d6c490407780ee25243b281190d861c7203bc11901da250c3168077023203b44a182691556405203bc00301da250c08c89450a5a13ac201807681db03b4338800318c6254c34b8c3b129503b60018033013e15f408c86c301da156c5f48953043a05144fd8e250c462e2a076c0ed0006027c4a088590b06161426781730762254c1dbc8ad12890ec608c8be90eb22a0c7a0827881db15f4001852b16f203b21d6c6a71a1909a604f8941023221640018033129e2514667852d014a04c41d68be90ab62e5429085231436160c05f846f099e1ec413487c50896252c4298106875b000c4a2852d013e25042be8033129e1c3c4a98c63151e19e433d83ac823300cc08c894f129a2e6451740138b66004c7b343af8b661aac52343ab8a3a000a08cc94d0066253c04f894110b2000c18d814b12a60eac33d803701da1cac1a888d10f8a01ce0e08a2f059601cc08c43ad8a6a2524667805f038213ac77683828757254c0018727006e03b209ac34f048d03de18483f7026a03da004c61300110e362a28ce486fb18bc1be43858e1e13a21c1c01710650e0629a8fe883bb28c43f84009801207721bfc80905b90df617e88ce86f3022c30443758e4644e21b9c77d109d0d6e7418226827304e47944355911a06a219cc6211a2d0ca600b86fc80df122403743258c42334a18ccc65076d03be077845a862f125c32c40198032221218ac7751a0d089631a82248627006c4364311803220ba005c01b001509a63ac8268840b18b4102430f8eea2a82186c2fd1ea90c16361807e860312c404642eb956a4362173cea3044d0ad6642808c833b224c133413d833a04f201fc03f1add0aae01f88d480db00fc036429d807e211214cc03f1a6d0a5e01f918c852b00fc8b74293807e42aa146c03f20110a1e01f831884eb00fc49c426f807e26da133c03f10fd098e01f897a84af00fc4e7424f807e0c52124c03f0625090601f8316847700fc3bf4227807e275210cc03f1319085601f899c835300fc4a841a7807e247a0c3c03f139105f601f89c082bf00fc32541498abe000a08cc5210a4e052463740ed92a614c44a4403588e6149a019c0ed0d7a05640be81a70232085401a815f030e07f41dd8003035206ac3078ac5044e085c10c867f12be462c019833d058e1fcc1e288630555089e0d3817d023208541dd8035000606a40d585ab169e25a210cc1a702fa046410a83bb006a061c00181a90356183c5628c630a62292c33f867d151e0d44123881712b627dc4408898835726cc4e5853120d506a64e18961149a2a3a0c3c03f034e04644ea8c9f042a417c07686bd02b1057e35e8187007e00d408c81a7042a0eec0be86bd04f21d541c281a9035639ac007815f02aa3e8410c864b08aa115c24991a511b6089c07a80af151e13b44ad4227807e469418c8c131a59086635e81a901da08541dd82191c52019c2468f1484331af40768666835700fc01a80ed042a0eec0be86bd085e130425d864b0cd61c1c13188ec83531af4076815903561af413c875501da08541dd8119034e05f485684930106236c11d8667057a06a46c58706835700fc35e803501da04640d38215077605f43258083167219a43338903035309e43aa8385172e42b473c84770a224694032837f1db634b201ac0ed0d7a06a459c886913f600d410c862f03ea279a0d4c0ed1d221af433481ab120e0a5c0d480671c52386c681421d80063f54525895f14b225220d5c119034e08540be83d5061e0eec8d28a8f1f3e40d44ad40ed8d1606ac07682990de219946f48907141503b60d586710232069c10a817d0006085c0768968842f3b74631895e835719c408c81a7035622dc37886bd18da27ec10e81130d1219c408c821502fa270c10b82191395085e44185ab0c1e173478386f512a63ab410b8755070a074c0308711059621b44cf421d807e04640d389b713aa))))) (q (q (q (ReplayFast.packedGroup 6 0x684569864d195238445cc83591fb644d42f382f2877306841d8c6870d7619a41d0c7711976152c2f64359947e06320d0cca906b206844e9896b00ae27320d0c359195206844bc895700ae25da0d0c3b10d2e0d640018ca915a6068431d8fdb0bb240fc67190c2834338441d0870f147e3f6c54b913505e6396481f887b040606841fa87e7019e16e422f43b186b232a460783a19fb62d3c81f4359995238441d0897f13a625ac86289c519fa2b4c1ac43a18ee20e8434b837284a33f6c12882f28743000c5698b990bc63f6c7408e590d4e1e3c6aa83a112ea255c8bf89408743178c7ed8a97147e0e843878e5914761e3c2d6865d132e25844c38dbd07610e866088711058e25944ac896110ba1ac42088dbd1706107c7e68061048d0e1e6f6894a86ef18bc27a43738c4619545e5436d8a660ca21b5c99b0b5a265a1accce312a90d2e1e48f01078d0cee2d7832885df0da41778083048a3632197c71105ae2862177cf9b01063de403242e38e1e0afc164905111710b3e29b91d6859b101407442b981063d6c77281c705c6031414340a1870e0282074c2c301d10ac62ca896a8207040c87e42138eb22fa4361862f155e09e441582b12219028619b884104260704675836d05ba1e1c05088a4853f392c4a6429d80f220ea14dc9b10c36261213bc199062109ce4dd8973144e2b8a133ce1114de289c7ed42658abe3faa126c88b0463158420f421386960f8a09cc1f909dd01b610a8453043101360268187186a1a7c2a7877100da188c572406d827201b432682990e2104e661a869f0ee20daa026c5e3024e098c35485b3000630d4126864d007e197c866846f1952029c1c58139046215a40264127830e049c44b821902fa1844326803f0b660a5c2e54127830e049c326803f04262ad41bb8dde84270c3c13a9091112e06a45d5817c824f061c093830f008613943b8873f0c9a00fc61a85d10f560ae434f81bd0e1a225c306817d0426166413286db05363ae413b426582fa193401f84c908ba100c622421389ca0fcc7a08213001d049e3b885b3024e297c3bc827504ca1cf434b8bb702f909960c5831505fe08be5a481a8824f062c2a7879081f3137463d8a11048a049c1b084c31c261692032cc7b1422019423b404d814e095c01f8661045e197c13380f908da013419d8da9053905ae0f186191cf63da4106820b087e0aa40b5858a845318ec1324225999e26e207bc62f0576062c11b877d0b8a36441b988ab05de15c407b41ef8a8214f41ac83710ff107a662e81e90b6a117a0f4cc5d0be217bc0f488788387070c0f7908884470f7441883ed0a7e2d6c130811d0d0236d43248f0283e31d0c5c48582830b0aec55a87730309073e02086471de209cc114418586ee061207bc2bb2056143427185a301ee297c2ac41cd8956191c15d829f044a07ea0a3cdff179504e61c5874880cf0b34167406380ce018c2ac40ef8c3e34d2039c183115501c63be832e80bb09041f8403f8006073401f82271952051a01fc215039a0c6c0a3825704ce19c4017867b0a6a073c046803f04ea07c407788d10f8a0f5c038818300ba01ca038c257039a0854017867b039e023401f827501de099c46887c507ae07c40a386710446070403881a700ba1c8c8a9813880e308541338071040e086209cc3a90efa40ac28684e30b4604e42ac429587420fb2038c77d09ca1c3415c805d00e20ea41af83d88447095c18d853504ce01ce03981868427142425f40ef839e02340f88147007e09d410a853504ae00bc39181cd0ce2044c109822300d20a541eb84e304ae061c3be8275011a1c3438182b3037a003c26584c923b203bc1d5d0ef04310a5614a82148447044c10a80670572156411182958316069c05c8294864f13945e7429589da0852111c77d168a2a048a883eb001e1b9c80185a48427044c0a381f10efa00bc0e686710c4601740c182130faa01a2109c1f1028e00bc33881cd00e3188c02e83a90306021c3be8ca7179601c442f91d883e3073c046821504ae099c131821303e23bb446841f18d620f7a01fc1cf011a00bc0e6814704ce19c431d8223007e38340f88ae90352003c3d4829304c5088e017863b039e02340e681470ce2088c0f88ae9001e106c149c63b0efa0aec0c18ab71501088e017863b039e07340a3867104261df415d836f156e45441af9011044606248c44213883602320e7c1cd006e051a0e6c14704ae19c403681cd05260a540e782130869073e0468293044e0a540e6806d014e051c12b86710756188c02e813b04ce073c1cd83270642045c07e88d08757029c046839b079d0a4e0e6814700da029c12b829302fa000c33883ab073602341dc8b7c875719dc33a82670ce20eac1938321022e040c19a822116fa03f404643ab839e027c0464293828e225c0e641cf8ca627920e6c0a7039a06a460580a704c607340d48337070e01b412b8657064107360a381cd15a60a52080c3230642040c0808653045e08843a4856707d9073612b8671039a329c0c385b3055507360e6827504c6029c10a81470526073c113833d07550a4e149826285cb048c053426b88062f2a111c77d0ef218ec15d8ac9008a454414f82228427188c53041158a42148c2378417022a23c20d7c2e505d20734143414784ae051c0d78434828f051c0be8437011a) (ReplayFast.packedGroup 6 0x26cc4cc8cd11235076e0ed88bc84d325844ad878312b109464af896112b630e44ac4249932a037c4f08a6e847b0fd420f845f048e14cc6984231921624943f2894281cf222400540a18e1e0afc2e58cc51289003678989788017039c00580a11eda14ac5e383350d2e003403b8bb1035a34ba073c00b0066039c006807713323c4c4cd42138c2a2602073c0a101ce002a0a0c561028216120ffc2bf026214b46688a7d19d60704253845f0f7a1f2406a8b5f1be2066e0e382728143002c01980a082d335fc0cd871082970ca472782de8143002c00680a1181e1c440a58b988143002c00180a1001a07fc03b875902d21b0c5f4814b042634a48ab8b99049223dc1ea80470e223e6427d85051b323bcc2968446814300340ff800b00ee000c433899b132a25bc15f80a10296256a0ffc00b006607fc006800b041b309c03b41ff9e9a002a0e3c55d04610686143831c818b26d44d9805712bd003600681c7034213ac2768403015e020c772837b22f5003600581a112de03144cc87590d2e0834006895b04523f7a062c00b12de03144ad8a6303b20c12062c00b06d208f4062808310e21cc409b917b09363a520e3c00b034214ac7b640c586d22afc0418a8d0d4221c40e382b91d5e031411582868343002c01981a0806b13ac20584ed14fa341438882c7004e1f2440883a500690686005875904ce06844b08975058e1c446078a630d862fa40ec84ff1f310686005875904ce3c7429581a1133625944fb82c713161c444138c0e83432b4c00585ad0eb23c7429582d104a207fc00190c513ee16b442e895f034213b2133cf1d06d229b455a8fa7025a0cc2128c5ad182208360a5800a84170f4413441a18382017c3888d0509d6009c205881909c20ccc3db90d481ff14b4079c55f1ed61d6c07f84eb0a421f646f583fb0e2d02fe3e080d48017082c00582b10006068405f89a11376255429684eb0806367469c81ad0c7218ec5d883d9066a099a05fc20b0006002c32681a1017e21844b7897304e225042af8d31057e2f0c7b5871104e61d6c2db85b5118902fe105800b000619340d0827f147e03cc2af852d0eb62dfc05f40f392920e4415f80f30e8a1c442f483588417002c1588ad100061a1c32681a105de25fc4d089bb127a14b42758131080636745e58d39035a2734306863903c62644106820b087a110415385f704a2160a177c00303420c04177897304e2255c1b48e6c8603000c00582b115a2068418d901f103e188c3a3855f21b90bbe001800b03422f6c177895e85b3107c1fc84a68563000c00581a10e460c0415882d9134226ec4e2852d058e27dc38889910b56392c4e642d98c9a0f342af897313620b1c16c43018c9a10ac443897f134226ec4e28955199e14b418082bf017a02d41bf84eb0e320d24209880104421e2c2e6442b879a19342af89731362252415f82d987221c442d583588563000c0d082d905610f3613f90070d2a44f216cc2ef0015099e3728a3c84cb1aec03f4251896e20f20d8c5ab0c1e38f47018c7507ea1b5407481bb0979063e1888801113505c62b18565076a01e43e087f3069605cc2bf8d1d09d9002600481b11705009e5b7802681ff14f40c740dd932a20e45bd40bf8a5a157c06e8a3f0f8e09ca005c003017e1a5c0d0800b01fe26844e989bb12d614b41638a2f139a05ae13584ea81ff38441338a6f12be0b1c128400b8006068400589d312f22f6c4da400b817e000c34b85bf034205c4443897f134226ec16c852d0382273427584ed0b6628bc20180af00be0afc4aa8369157e08a428f8331025a24f40d680ff0aaa149c23e846f08da05ac00541718006068413f82d904ca05c216cc0bf0d2e068467e8623179606b421d840309d614ac296873b111e252213fc99517b625ba100cb4912a905c64b98b47136502fe05f800303420f3205fc201134206844dd89c513a616b4001852d1872341438884eb09da102c05f82bf12a902fe05289bb12fe04c429682d1017e286c5ca852105b2160a05fc2d1014a27144dd897f0aba02fc4e6860f015e264444381710df210ac49e816502e6248c18187a4817f02944e2897f04fe0ad40b880be84ff11144c8417182e2048419983cb078e205413f83ec817f221c2158173017e020c2bb87b0885716b42c58011083719dc59885cc882f43144b5405980b20bec7a544018b5a19dc20042d988da135c05f87b9103509ce27683a50a450806001820103421f64139896f12e625e44ba827105b230e42c18f6b0ea110060db85cc84e72b64100c1a10006157c13980030abe06844da897315c6157c4d885ad12e615a42b387410d621e241ee83f50f6220544058b490bc6265443785ad0e22070402f8027081611bc200842b0c3636f45c182011f9a018442b831087c720e457140618cee01842e643d98d1a19a433388a7091e3672069c0d307d9019e206840500ce088216bc2c506260b5c2e743d7837216b460e82c3058a155c2e78313079314dc75343b98ce22ad42e685cb02261c621d8c60f15fd0e8626c8d94834306841e483a102fa0ec40c385ab07710f260d0808d0ee2095c0268de503420a641dccca9055506860d08ad307720e841e489cd12aa1bd44e243a195a61a1c3b88ca9147a0e8460f846087930ee456983c912ea25dc37a8940879f460c82143c98006)) (q (ReplayFast.packedGroup 6 0x260207bc037006601dc08d8b990376246407b891c837736144b08c1d12c9046e0059179181625a2069c00b01a6069c10a81a9044e046c05d91b90005046e31684e50006478c4fc40d38016034c08d8867132e2684489899f057e04e472589810c36048c3d48e0518f2256c4b780df125a403473e80b117c206440ed41398016267c017899706d630a449691811cc60d344ad80df12dd046e00580d30236049e4e181391231046e08d80d3024e04e442881b7915a000a09cc0bb02ae000a093c00b0d76248440e8b771275046e06980a101cf002c06ed1791691034e005857d12a6252c4a280cd0d76392c4a18dc916ee250c208861b12162164492823110ae108440b860b03b22f840db8fcd048d03360058953014300bc026cebd000501261b08300807702ec27783850e220ff416182c50625002e01d800b112e0122025cb091795012601d8ad3001600ec444812700060124005804b0142013404f893c8143012c005809f13890136025804d0076002c15f80a113a615d461240a18402039c4d0404d80ee2552025c049009624cc49b80f71249012e01d804d129626fc8ad8997009632a44b0409b8546003c0c183f0809721cc01d8ced137a026c02589870e2216ec2dc839b01ba0f2419f840d154e33545ff82f70442077c069845e8097145c025409b90e6002c01d857d0776000448c404d807632a45cc81391336253c4b281b91c06302c682833f06760b7a025c00b03161dd401584e50c5a1f0c61a811b1ae1000616080bb164a14dc2998ceb09de0cfc16f86d900321f3c6e58001019a05e46e7403b81ce002c01d91cd001600ec02582d3000601344e2841713a5013604d80a10abe29bc5e1804d13c221740f740a1936a43144af404b80160b4c3b982668077039c01d804900960c7c053404b8096002c3b986970141012e01d800b009606ea0decd31062506ee01d8127853208ba01dc00b0ee600ec34b80a1009206f40738126830b3fd44b24127830a049c01d4185807606ec00587730d2e02845cc8185136903760e08ceb09de13ac19f836c81370cc44e2403b800600ec04d80e7009208b415a89a101ba14b47258b9e845b00ec04d80e700161dcc024831f045a1a1c7258c6904a108b611680ff133508b6539804900160eec39181ef128a265c496836b057e403446c8c2883df157c3a186af0fb214b466785230a423dac0e080a308de231a01dc0e7013600ec32680491e1a1c8c56281ef138a255449e89a1139a0afc1e48d0517563c2440041ef80923c3456280e7013600ec326800b07761c8c2af80ff063e25144cb88c1201a17342e782bf09060ffa01dc0491e1a00ec06ec9c513a6255449e83d7134100ee0248f0d0016157c5bd81ef01ba196c85f90c300760f5c0fc409b81ce002c3b98049136224c44a48995040226d43438c690135080630e83d683df2dec6678838837b01dc6744185945e0dcc4d941278376002c3b986970142000c0248127030906ee0058773009228f465d8e9b14bd06160c289d30ede28bc4e64185962240fc5bd41278d2e002c3b98372814331a4005409b813627144dd893d12d626842968e0309d60f24698833f0625026e326809b162203fc4ad409b863e257a026cbc312c9012602680490c761a5c214404d8136002a024c04d01ce06146078201014201240268185001600ec0018b7b024d061605080e7030a000c0dd89bb138a264461c89a083770134050800300161934073824901fe049e4d889490dea26ca024c0a1009a039c00583bb0e46049c0c28c0f009219c455a81130376274c4dd808d110e25544e289a11246273405d860f112208b42ab82dd181607ba0ddc1bb0005012600582bb0c8e1dcc55c8a5f0092454439e81bd054232d20ddc127030a10e4050804d01ce06ec06e804d014207f41388387052209cc4d842918c1e26cc0a9891a84e3303c005871122b62e641ad822d0d2a2522116c2c5077106ee05081ba830b002c15d86470ee62ae4347412781ce0ac4001804d001602840738249024e1c44177915a824f42e413885ab054d0286050800b03160614184850d062a378411640a180160c3c07380a10561039e04f800a81430134005830f01ce049c8c28c0f00062b1418e82910e2219c4050915a863b1cfc06f899b13c22664489895b173233ac1798aa705e10a46005871122b62e643ef852b1cca13ac2088290824f002c0938256856325544d090c91daa248a026c445009906ee0d4821504de33440d3415381762c9429e854109de40940dd8719002a2d92026c2b10016013406f8997133604e65cc8c1c809b013400582b102a604e40c2836307a62e643538003063a25544e280f713a50c7618e8331936233cc4b0431d983a2dec4da41398562000c09c89b1123233444a5413982720bbe5a489491872250a026c2b1009a25144cb899b01ef0afc60e404d81ee0ac40268873137e24644a58ca912c2000c15ccb4f03fa16ec177404d809a03dc005830f056207f415c800281ef002c0c2830901ed0c0615183f285df2c9429b8533204a1bdc12e8796857304e415c82ef1692250a177c61b082207045ae8a7d09d62d2429b88b885732d244a741398b5a262c2088138809b0ac414c800b02a602341588257009a1dcc74e82aa8563002c3b986bb0d0e2882153c9b1132e09ce668891884e3) (q (ReplayFast.packedGroup 6 0x249209cc2c114d1039e073870281e30e4c68540eb8cd2232c382828f057903062af80c081cf12e433340c198c614c433881f0809f013c0da82a902a20b841e582c502ee1eb406040d3947e034a06ec77d20b2460a069c7891ede0f7a024c1890091033612387a10fba0b1c1cd8cd51cb2074c0f540b187363a040c640158072005201dc1250b9a414412e86a280570acc0074015848e0bdc3e787b51fca030a008c02b00160044131801504de089c0d480f1042900ae0058015002209bc10a802b0432089c29f89f702f900ae0088215002a002c01581870872089c137853f035205f401d82750c8e0aec05881a7039a06cc02084ab061207ec5a187071de207b48658ef5099e326485740b182fa054c137403b8b5614fc554871105860b14775831309d500ae005822704de14fc72583408023002c0088945133e265c00a89950056260443381390c9a00cc4d081db0016267c4a28e051922219c7628247106a1fb417b812312b6186c1dd80df125a40346e38d3d032200e433680e902c23dac16d87251755004600580150056004443989c3149a26c44a58987163e3bac1a0872b0e4e19340198353116a27142068f031ed634ac27980bb05121922008c00b002a00ac05880dd019a00448c2841101a600ea06ec0dd01a60a6c30d853f163e25b206ec00b131e46dc4dc897d0c36380c5ac8cad065e1c3c2d78e5f0651033600a802b0162033409180d30536186c29f89590682073c39340d39c0a034c387814a819b002c00a802b131e26e461c80028163002c4a98949080e250a015c00b0056267c00a8995132e25144338439027200cc4d081db0016267c4a28c911d8a219c70282470fda0bdc3ca82210246256c1dd80df125a403430e8dc7007a02c43c585cf0c7a039a015c00b002a03340158873138629344d88b1f1dd625d439583410e4e0d4c326809f116a27142448f031ed634ac2798e4b017626f43d386488057002c00a802b019a03ac0018033028a0372075c0150056033407581b11c0a07740a580d30c1e26cc07889768363002c44189d9139626e44be8e9f08f2404c0d8402b802a033421c80eb0023004400180330056002c4e589b913a2183c2968e030aae0f240de84ea8023002c1dd822d1c0a3bac0ee83e50296034c30789b31f9227345ad8ec51ed634ac7248011017622c42c541dd80163bac702870f05860b1406983130c1e3f24275414b8b62052a0e7c67103731aec0ac40eb839e111400a83e5019a10e40ee8e4b005e06e4075414b8b5e3b1c0a541dd80160f944dc82e712763edc7018beb05b61c445cd8f63017a16bc656878b03ba096419441cf802a0afc06640eb96b624c2066c00b00ee254c42c8949129625545ad853f1ed600bc33f872b1a5603341a8889d053d033600589530a7e01dc4aa8d2b0e56252c33f8673005e3dac42c8e4b070e25345fb889d07da36d408e4015802a033407541b385760c240e7412786de19c402640eb830e05f41fb8c74802b033400a8945132e230407589a1006604e2075c00b10ce25144cf89990c1e38f47028b2101d5039e02a82211006112c20a81b2805700bc75e4015802a00cc066820c802b0054015800b138621cc073800b024d00ae06680150056461411782310b56461406942319312104419785b10b5e2d646e48e05065108be0059185131e46dc01dc9cb0b560cba015c015019a00ec116822f0c1e18744e68877005508be0668015007608b411789cd0b56034e70180d2845f03345628e051dd606e401585ab1c7a03ae7ee889c8057145c27289350c8e01042328b050f5200ac4bb403b802a0334116803b1e1a183c4e688770f5225dc0758c26807700ec116c00b0dea272a0bdc50909ca410c2d48593230500ee7028e0301a61c3c2d58e510076246a069ce051dd60b5c3884015801603344a98859002a039c005894d12860e1c85c895312961044783867110b2242c06981fd13ee1c441fe82e281a7242c4a1894d070e42e411c89251fce057c3be8cc706490056005894b12aa03344a6895310b21e9c7268015000614d428e8ebd04c2034c776857881a7002c42c895312820bb44324015801603341c390b912a6253471e894b1c9a10e442c890b01a608b40fe80eb12822b6482b8eed002a40dc44e40eb8efa0dbc15d88370ce231b435386c102f603aa116c0cd070e1424272894d2172252c11c804306aa3f9c3be84210d4e11742018f070ce21c241598b05079d08062e78f0704be09da069c00b129625344a9838719b2393485c8859005e364c1a0889b0e521d143a185ef0a92097437740cd819a085406980f7052e002c1138ee30005033606681df8d86277a066c00b019a267c4d08945132e219c06981231c0a256c0ef892d201a187473e8c551a7a088428680f7008e1ea47ee8a1d176225bc1f680af066a1df40c584a301ea40447a941df8016267c43380df03b71ea44b741b98c3a06e47018e051dd639f47b1822106261d32066c1df01a603dc0668a930222076c00589c3131e46dc701800b12763edc2168c57143227dc0c88e090916098419441df8016254c42c80d301cf036c0db40cd81a6033407381db81b6000c0ddca73115903de7c1862d115617aa069c00b01a6000c03b8033006e03dc1138215007e029c29a83430e5903de069803300ee03dc09c411b8c36) (ReplayFast.packedGroup 6 0x14ac0028011062a21644aa894d127e250c30a8727151e05a43388941129e1df43608ac9028902f600180bd03ce25544b58d81134102f60028011017a08c40fd81eb039607b4093820d04a20cdc1e383c505820b7405a8c0b1afe16dc2538734824f0b040f5863900b628bc11740bd800a02b42958003017a25347d18011128a24fc42c86390a56016c4a781690c2e049c49241698e4e1cac1a3839d0f6502f609180bc829318e456740bd8022057431c805b02922ecc1b740ad800600442df80ad017a21644aa81fb129a24fc081c94107162a3c777853905063b7205ec0bd015a000c18a823103d608340e5825105820a640818deb073a04140b483f4815b02b400180110b7e0c7442c895503f6253449f89430c2a0e744a28dbd1d7a14741a283470f6622d218ec0bd000a004418a81eb03960b0438885b3045e016c31d8106862b000c187c12303632174049895a815b00140088003061202b428a81fa82bb41c40e540ad815a02f605e81e6815b004400283090a1205740d882c10c7213940f5820d04a20cdc83f83c7054a05942d08a2f045e1a1436080ac836300140088309036105760ae81ca86131424272877d1c2e167c0c49183157a0acc19343018ab638c2179c77d00e20d7c3bc414f8c4613443429113029d06464bb819103d50bbe1f1896e85ab24b40ca899a855b079c05e895485073b3431f4259871621041ce88a88363048c0aeca430f52255a0a4c12312c6249c0ca8964821f185c30a892a820f16f40e640bd824625aa02dc6850055001600289bb02ba0bca002c15d000a000c02d855f029207ec10681ed199e14b47b580bd016a148c5bf8d2b020e1f1c08741498abe178c2988149163e2e5442c83b681d71aec075405b80b6079a0aec15d0362000a107c8d1044214e439341b190de07a44a48093132905760ae823103ce000c0f681738a5a07bc079415d877600142f18003029301e44d0888704b2255203cc5310abe1d0c3ec8f6b1a5628ec14e815d0bf1018e26888a71a2500160088005011a0854137822705aa1a1413782270a7e000c2af87430d4e1494333400580f200140f389bb00b7211c810400580f2018c00289b3129225cc46b8930800b00442df806300f2001402d80e185860a0a002c005132901e600885bf02e6018c0708079129207a44378003012714d459288ac80f3018c070807903d6073430b81b105dd01e603180e10776004429f8b5b151601e40a485f880f314fc3958261151616fc6488079077616fc04941f9817607e40bac195121103861dd894503da219c4ca8999125a185c648816f203a1e9c7ee88e50ff60fb411082ad0f9a150c10787271e0603840ba42d5807e2d6a12cccd11159018e00885bf00c605ce4e689a103ce26ec443884712aa3bac15e872b04c20b5403c8171945e274a03cc64d047d018e03c82f3002201e42df800500b607ac0fe820d1d3e07ec161874702e21e1a02dc0110b7e14fc5ad8a8b1ed61cac695826100b625047768021047d016e29f8a8b0362018c80d4005928a07b4433899912de0b5c7b88c9102de0d340028e9f08f2150c1f688b50f62075c12f817300b503060f6812312b501e603c80df018221bc0f4894913660afc7ee80030a6a06ec6f58d310f090306008863b018207ec0f581b104ab3c4c11741b18c9a0bd2060c2bb0182000a049cb5b0a7e1cac1308d2b1ed62a2c775825500c62a2c29f88b509123c0c3d384f30176192203cc079129207a4091895e80f301e4049894d127e33b44a740938126048c0f5822f04b209f2049c1cb10ba018c4b240798576004431d8093128a07ec4a6893f0a7e03047b5816f073a01e41da87e90f9606c2049c0110d0a193418082c1024607ac0f680ff02de0e7c1ce83b50f9609645ff89e517de024a180c64d12b60bd607f800280c7324403142f392921a6c0f442ef97e608ba12acc91138e018e6d583bd00c506c64a681fb127e2e647d4839b19aa2ffc326825503610bb601883bd048d0b9e13e822e8283318c29881410d710b9637585a0852b0f8411341d581161afc1f540e78d7621a433380e709720dda031c221191207543a187450ac60a52005c00b00c50896005822481db002c07642df801615620d5c00b0355092e005824a843f002c10f42d780160bd2169c00b19190b160058d728587002c6e842bd80162f7a158c00b23650aa600591b8854f002c8db42a1801645e214fc00b1f150a6600591768523002c843428f801642c2144c00b213d0a0e005902284ef002c7c4427380163e3a138c00b113d099e0058fa084b3002c7dd425180163ee2124c00b05cd08ee0058a02846b002c70e42318016220a117c00b13a108b6005823a844f002c113420d801625f20fdc00b12a507c6005892083db002c4cf41eb8016272a0f4c00b1371079e00589d883bb002c4c741db80161a920e7c00b13850736005893a8397002c4b441bd801606a41728226836b19fc26641b3839607a43a082f2831b1df40c641b183ce08d200fc60f17ee39342d5907b023e007c1ca8eef05060d2a08fc60f0b5638f45fb84a100f20d443f9811f0e55064643b87a8831b3df41f584e304860d7c19541618ad20e8c3a3415382a60d1c2c04153a0ea183c2d58e3d113a05461cd854c80571df436087030e0a1374015414b8a321bfc11041458b7a)))) (q (q (ReplayFast.packedGroup 6 0x4400c85710306021c3be862315d2000415182930116018c23d824101360cd41b0835f09c6476400e8abd0731007639581ed164a07c2000c01100320eec2be85bf029e0c3c11881cb03da08bc00e802503e20ae400081cc804b1a642b880c1010e188c2868d4f0106107437085dd0c062f8c03e401d80220064311830f03da072c160801d03e202ec277858d173500762b880c103061df4286804b0b4500663be862315d2003c5969167160629146ff8cdc801b00340d4808d00320a541314019800a00340c381a9044e02240018011042a006400e81a680330afc51782570d0a395c25283a90115003600c8003004a0064001809100920064001805d0122003409d8019000600140718231041a07740f68dbd079237ac74f851907ea1f343f58221069204140f880e901c1041676a82cd1639038e071919f0be5038e430809312dd033e04985f281230064001809100ba2532048c005002218e4272800d0032000c04881fb041a03840f68231027604140f88b25057e14dc58e87111afe0d242db8deb1d3e08f2048c005002218e4272800d0032022400180911282038c067823881c7251429a88590b7e041448583fd09d61cac3938b47016f12241a788b481230014008863909ca003400c800301c60d34048851d016d033e284863909ca15c40c080d70b42141c005824b019e0c6422888a70bb90246284863909ca0d3439585350121041628485710302035c02085a10016033a071c5090ae20ac44b78b25121e060406b85a10a0e002c06784511c3d033e26f906701e9003600c8003001a00960f3895512fe0d3453a400d8032000c0068025009321640fd894d1282250c74f89450a3a36f41a7814a804b00640c880cf001a0064001800501c2043c2be8b611bd628ec049892d009225bc4c082d7069a3a7c51f80250a7237bc20f84230ead033e00c8191001a0064001800501c608340ee86151bd63a7c51f851907ea1f343f580e903e2083451f8deb04620b0c3c38747057e033c6bf81b281d308340fe857d01b60b0c0f6834b057e346c0bb40e38afa00442df80e91bd628ec049891312de260416b8597069a278c74f86150a720fb40a587ff102a075c12f84d905c2038c20c40e981b606ec2f9400d8032022418d8003001a21640fd894d12822514056c5350e561c9c1a783511d3e37ac51f804f8296107c24484810f8e230a006c00500220064001800d00ba02b40708011009e02de88d896e815b02b412a80b70a6a2c9448788510f5102de27286390a1202444b740ad8a1218e4272868502921b0479786670e0e003c260821b08c502464338b61163e278c74f85190a5614e433888d10442266c7828f2f02ca460c2d0400d8032000c006805d83d626648cf8976801b00440028003003200340708011000a000c00c800d01b615f4024804f8a6a2c7c75e89290ce2065480d81490d8240b2024c96f10ce24b41a6872b0a723a7c51f804f0295003631c84e5101e10bc00780490322003416182e6801b17cc8cf800c80931a147974019809225540f380890006001400c83a90116268400e892280330124008800500060224038899112aa079c3be89a10a6a2c94491818b05e612941e48dc91a6213ac49e9011080a0afc19a801905b501260448003009207ec42c83bb063600140088071128602441d4808b00b902460fd8011000a01c44a1885907760c6c093805d928a242c28e8ebd1b7a0ff43c0404981220eec0448003000a15f400885bf009204ec14983a90ae2022c02e81f1046207740e681ed01762c9476a8537080a36840748dce80bb004414981830efa16fc5b08a3b0126266416a864d015a01745c340ad930224b448986150e561c9c1a980b7116901761d481830efa138c1af805c811715c40c1877d0a1a035c81585a302c6138c09682de809302441dd8089000600142be80110b7e02b411881eb03ba18540f683c9009207c405d8ed5080a022c0e68dcf007236846ed813f01d305e40a180e90fa1022e31d805b04a9012617984a504e6022c02440ad812202240018005024e02b448d801d133102b651d8011020a1df4056805b00921a1430681d501260a944c0892d203a345c48940498d821df400782a30566012455e818c815b02b40fc8156824f1df4286818b094a0acc8088b45066a473a082c0df0a6a13b400b850e81230014008808900e3030431c877d061201c408280430122040c1af83db219d041618485090c7213943be846309be10bc16f800f05660122081c77d208e062c808918280e30c24284877d00e20aec41b82df031212fc02440ad81be0b52044c1bd055a0224056813b0006049c081823103f607ac1068251058235fc5978139053e0e746f58197020a231a081c1270112000c00885bf028a2164081894c828b048c093c089039624fc42e89571c22096a044c2ad015a000c00280110b7e022442c81fb129a24fc4a285350182250c30a8dbd0e4e05a43958345068e22d2044c0ad000a0eec09d8089000615f400885bf024e0b04091823103d607b406081dd0e2216dc2b883c9028607c428680d71f55050e05d8ed517360b74206825d048e0bec3e787db02f2373c0df40c183061df406041278362072a060c4e5017b15c484240ad837a02b405e81e703f607ac0e582c10a5603043888b250b6e050a05ec0bd015a) (q (ReplayFast.packedGroup 6 0x42062c9170a620a42008c003035603fc06290170e562a3c6da8c09002225b2062c531018903fe4ab896512be256410b86ad077a19ec2988a4b075e0c2c12640fb8b7e00cc001843902fe28ec33880e101d203fc07d853509da0ff428e9017151e13ac1308c09125212241768f69038e045207fc17f12ae25944af892704e2256c7768b95077a19ec7b48247038d03a600080030452100c0748ee312de2d344ca40e984e213ac4ad40bd81d2036c02e80cf000a00cc0018101017a041443b80fe820b015c3f341018c763d6404140ff915a266207dc96f14fe265207acf5f000103a6000805d019e001431c87fd01d2145c27287650ade46bc57a831702660b7a074c001019e1ff402e800301b6437429880bd151e2184456896e81c700a400040e1915a244a008c2c70021035e53e88ac817b217405e40cf800a00cc02e80cb805e032200ec56f0eca0072064c003015a3af44ad40bd915a256a056c72701333b741584091805e1c9c29889730212257a02ec09f0009011e025896120f61e82002c00100ba079c023800504ce2b4413b8fda80bb000c023805d12d601ae4bf833d14e9017600180471c2201744b18977058e0cf443b806b138e1cac39480310a720402035c64d06b101760238e110006001404c809100ba02642df864d00d5024600280471c22024404cc00112ae0b1c4fa827d12522b444bc409393ea40cc406870f05920b2c85086b5147e21e202ec38b00ba3b745478deb04fa05441ce8ecd09164532035c38b067a017428e8edd151e219c035409180062174056895a810b0e2476540478002011c0f381cb03d60014104810680b707b40f381e90fc203fa023c001000602144b589cd000a16fc104893d134214d4048893d03c60b1c4d0805b1322011c51789d309d6026434284030bbe032c0d6809317c2248a02dc2c700b605c2049c00103160bfc28680fa812326840f182c70c2e221c4dd82d313ea1cac3938347068a08fc176900b01222eba042c001000602f43068085000a082406480290086024c284830909ca016c26f8465019e0b7c2ea81371f19032608789890c4224d205ec0010006021400285bf0412024c2be809d008602f46d985350a3a3af41a280c903ca19c406784eb115a122445a824702d23b044028817131224d42b383a0819f1df431c850909ca0c9c086846305660a12064c5bf0c9a28ec11f40bd93322784611405b8c72030402d409d82a2036c04e4093800208241dd8a3b012502761cd820313c9024e03b8ecf19a901de0258076810b21741dd895b000614d428e8ebd04c20c1c044406b9d9a122c45a405d87163bba002c08500d6384400289bd138a25d44b08997067a0b1c02e851d04b101764ba8e43200d0016042806b1c2200144e689a112d625fc2d5860f067a0b1c28e8eef00be41ec5b58321064604f46504005810a01ac708805d000a21dc4bb80bd1331022e2be808a800b0214035805d0c1e2b1483a8093000a022a02ece1112c621744ab860f00ba2aa48198eef1cfe1282042c1eb039646440e7406b810a15f403589bd138a2584439809301170e6c16380c9178501ae04580850afa027443b8963133201ac83a80bb817622b2035c96307360b1c03580c99cb22a5c064409d9c9a02743078ac502a6000a04ec5ab0c1e41ec56283bb12b6000c044c04b0a3a068c0ab408580960eec04489bd138a26c44b088731f8a265c526839d191205bc1638bff0d521cac042822281130224045c9cd232225aa044c08b12c626cc4cc90750a7e36d46448ec51a560b1c044408b8b56183c0ce8cd920f638f404e808b000a417416380c99d021e7a05ec33d151e3bbc2a3907519be2f4411988f5078902ee29a815710a602cc03d40b58ce200bc3608708813b012c4b1895b12be09c44b08cd916b605bc3958bfd023a3dac1f6409382a2054c6f58fc5058e0e6c66a82031afe0bc2048c4b5072d022e0a989b30abe01aa044ce59162d01de29883ee80bb258c42e896b003e2582025c2d1000100b634883808033318c75e899480231ab41d78140800b36d41cf84a08003000400887650ade29940008077000a00cc02e4005800200443b288b7000a01dc00c8002803b139401680bd02aa3b8200cc12302b90046000804b000a01dc001801d002207a40f88cd103d90046008862300021b0c5749195000608740e8809d0ce2003c8b08018803b000400280770066000c00e820d045e07a40f68ccf016a07fa00ec0db000201dc001801d163e06ec03ec5311329018e28e8a4b1329012e00080770066012c02ec22f1e2607aa025c005000201dc001801d069a147456d8994803b00744b74025957a176c034401d8a6a2c940dd400d84f23cf2002c09f00030044002800d0006000400e80250096188c11c8049010e28ec031805d0d4e180c03e8a1280c7079c04989a080bb1d1406782c280970044002800d0002007401286230092011412788d30105012627285090866111479c40258ae2188c07b850d0302035c0418f5b1426011c0d280f500fe032409b82e50b450076008862315d222ac0078b2d22ce343452291610022188c00e8699083a337200ec0110033188c0a3870680030014001800d0022006406083bb0b7e000442c81fb1286251429a84ed0e56048445684eb1b921c9c3c0826100ce081c2dd88b48003) (ReplayFast.packedGroup 6 0x19c4b78053933228fc029409d8052036c29a853b056214e4433899720ae28fc1b8822107222b643e9874502ee09b201ec0850082036c0018091087203dc01480db1e1a022c393802f158a193401e8975126626f404cc1e3147e1e9c6f5839116961efc17c403d80521cac13080db0cfa01bc51f8351036a12843c98ff3126a1e3c01e8db10e8901be0258261000a0c6c4b789770f421e9c6f588650242045c2b484f10a4e01bc20f408b8a6a0ac429c8867125a265c4cc8aa903c2052a043c92d0c3a265a042c02901b600141168087000601f400c80670ce200bc04289a0810f010401480db010e271415a893d12fe26ec762888705a6268415e872b1dda06d43c98817042217242754087805208b40208003010e18b400c867101d600ba043c02901b63c3456288ad04fd014e1a884a0808300a406d81fd0006014c118820d039e079c0f6804103ba0a9c30d89f71f9a13bc51f82c30e8a2a5c06c82e30b1101060008005010e014c0e783030082191c28b84e52116022c0e4846500d208bc54f849d1d52020a043c05300eb07a40f3800300520b0c53740538006036c029809101b601d406b80868103005c456407583fa036c03a80d70c5e00a44b783910e8a1a9c548405781a6083a029c0530006036c02b80810121015e32384e50a2e0104232840300ae3b8c039408180ae07f403ac02901b62b14456896f132e266451f9057023d014e00180db00a626ec29880671341014e040800300ea0a6c043805316b501d6040800300fa00a411681fd01b6001400c807500ce19c4042c0e70109020600180db0102024644388ad1341020603e80db00ce0202045c1e700ae203c0f584210761021e08d899680eb012c017800506361ca403a834106a20d3c52682890722074c2d68ec320a20c42042d185158a25bc4cb8981132a23044cc90571d8a2f7423c8bf7113a1e741c64081805207f44b78867132e007c2228998805300040148409000900a6000800505fe0d7401481cf01c6020400940298002001409582ff06ba036c014808183161df480883f107521292014c3bb000628ec4568029134101d6025802f06820dd464b8a4d2062049462985ad20f62d443d040739332183c4cb406789d6006c456405d805e006202bc0010c5e422c0338c6d010900a6456801180ee2652006c0f700b90016002801100ae01cc03a83050c460764574823b00520a3c589800c80eb0014413805680e700440e58057058e00cc150871080d701d4145833902ed015e002805700d6011c000406b8022015c00281cb03ce0eb44f240578022073c0f381cb000a178c1638c1d00ad014e2af852d1d8203ca022c0010ce2383408c87650a5d00ee4c08621125900a600080450c461d9c01d4011800200140088029008f188c3b040458002188c473403b860a07d40438379025e2c0a014c005007600a4001806b03be0242014c03b000601ac0148004807701ac008803b005e1ca46048045067a25b44ba873312dd01164b085ad04d100ee03583bb002201140888047005e325c0028053010200ec298807301c100ee002801100d601141dd8111008e0264029808b007502668648c4c8103014c0018535013a268201dc02f0e520d141a38c9705a6293481882890b5a1e0c01d40458002001431782fd00d600bc00880810e520cd41a08045149a186c81840818002001431782fd03fa0eec035802f0022178c0238729066a0d1c1a28081008b1df411b906f021601140c18f97055d0206025802f0e52325c393828905a629348188c45081e033201dc03b20a20e7c07e8220808f00bc64b83410e5204944b289610b5a4144023406b810200cc0018011013201ac001808100220264056864d000a178c0588f9f151e41d443080bb12dd02c60a8853505621c9481e838b19be0f1425b8281053902664ac895b1e6e2582040c003000a027c008864d010214d404c8b9f0bc6015a04cc95913ee2582040c0050bc6268402b895a80e7012c00885350a7614e44c089a112b6265c039892c80f3268403c899480fb14d403e4073a0ea005202bc2c7016100a601785750031004601480050102004414380730132015c0014099800218b46a64057805e015c04c8fb28023001407b8010817b449c00040818052020433880c8810b000427285170ffa0c0c02081c908ca12740ed4081800200a40028e0d00e6032a033c00109ca18b428b830300823d84102808100cd01ce725800480cf22ac796800e80530004002801100520172031c001106e01cc837405d8c5a012202bc00112ca249c4b0861d1df50046002862d0866392c0188d0d0c0e17ec3388010806300bc008c0190005001600881eb000a00cc11780570395004e10f81dc8023000406780110026007630687608027001402e80bd003a017405e8011019e000c03180130061018e00180c502fe19c407440318356000a009c617124e24a419e8062802303ec002805d017a004400e8033000603fc00989990a6a41aa009ca3b01c202b40188a8f067a14ec29a80851336260400988d1075e0fb2018c97912de0ac44b685b300620ff403384ea81ff000c4ab890d12b2249c4ad8eed0a6a13b46de851d0e4e061427580b304c20e0c0cf819917c103ee000800500ba02f4008801d019e18ec3b04011817a017406780050066000c0d580fb1476))) (q (ReplayFast.packedGroup 6 0x1c05280a9015611cc27682a901ca14a4295850909ca0c02011c0030c9a07f41068d0504620b0c16480270e3e14dc07d401b8022006c117802303da073c01a80030056073460e8b5d080200440f6857d002607c40e7823105920b2c03d8537001a0c4c123885b03b900ae3be802a806b004400d822f03ce07b411881e903de000a00dc023000a016435d80210efa00b400d8094804700440f58023045e079c13b8011039e16ac0f38a7b1dfd008e00881e700460082016c77d00b200f4018804e804700443be81ed0006073c2d587110592004c0f88d0500be19341188deb0f4e058420f8035094e14ac29b840b02f603dc01181dc8043193400881e703da0bd40f4401180420042015c005007a004c31780e300620aec11a80c71e56026c06486c507d1006e07c80648023004400d802f0e52325c1a08125000614e41588535069e26844cd801d81a6088200dc011003a178c009864d005a28ec001802b003603842be89a1132e24b44b79057147e392c4c080390dfe013439387290a72091c17b87cf0f6a030c1df83c30e8a01ac3c7404d8cfa00e40da82f7102e1ed442b80c30b92324c1e08734805b2a4c00e4011800a0c6c1dd8011005e0d043948c97024a013400180290a72265c4cd802d1259005601480028023014c00e86bb0c9a004c1dd80050006392c008801b130215f44d08867122624b40ac867118da1ca439381130a7211d400a40538c9a001406f801b000500b620080b0803b0074010c003000a007e0198020803b007c017801d0006014c1dd802d0e4d014e001801f181e00bc002831b0e522b141a085390a7601ba00fc64d003a007c5628003005a1c9c3958261003625bc4d08053132d00b60458b688057004c03e801b0102038200fcac5000a00f400e864d0776000c00880dd0efa007c02c80130e4e1cac33882610056030427285090d82003c05a85a701f20f9c062402b803a19341dd80110026057c00d80e1005626844cb8999125a260409d8deb0072209444e40118036219c00889a0803f000c1dd80130a5614d403e85310a7214ec43389131342265c4cc892d0efa05ec4c08aa90029007600e8005003e000c010c03700b9006e29a8005063600a439584eb06a20d3c00d81570e4e122402a837110261f2c6a383fb0059007e019801d8112303c017804d03fa1c9c56287290042007c0928ec720f6173400e87108113193402681fd00062b1400f85350a3a1c9c13088ad0052055c2758eed0166122445a807b0592394200fc96f1342265c00f8998810325bc4ca8c21134100a629a80290e4d01be058907b04a626f44e289bf1eea4332027c06f0576026c0c48c6d03a9013600280df009e013202cc3a70486035a027c00501be0eec00180298a6a001418d872b09d6098400d8489011100864de89c512ea2d1c4df401d833202fa009c005003a00dc01081e90052004c02781cd003a00cc117820d000607b429681c109d604c4201804503d6036404140458462185c51785b30d5a078c5b882cb0bea1aac16c4021803a001401b801d0026000c010804500310086009804f0006036c0108041013a0204667404b8096016207dc04b031d03de0258200802b012c00a40018342000207ac229000103ce0d7800081d7046400040e995a20002073c10b0001038e1be800081b309ec00040d79cce000206acee50001033e1048000819b071400040c38096030a065d0e3000103261868000818b22ec00040bf80960c4205dd129000102c602587a0815b41bc00040a39f22000204cc8ef0001024e025878081233ab400040859826000203aca55000101be565800080cf0ba4000405186ca0002023c367000100f61ae800080630bf40004021803a000c009807d005200cc02780db0e4e1cac130806712de219c49689951ef6266c1a883bd048e26647b48b710d560932009c005003a00dc01081e9003a00cc150822f039e000c01881eb104e004a018c029041a08c4002831b0c1e1ab40f6852d00be13ac38881c10262102c01384a70f92066a010c01d006600c200ec001007a008400e862301ee1d8200ec01d03d6000c0f3803d009e0734014820d01b628fc74f8deb076a1f04161903313ea0b2c06a402180ea007600e888701b6021200ec001004200f400e8001004200f40238003004200f4027802900de25bc433892d13022664028809280df036c06b4051872225ba027c001060603d2010c0db000600840484041925a185c4cc4021800200a401e87fd0006010421c85bf01b603dc010896f125a02644cc4021809600a406d8005063614d40f28ebd0a3a09840288a3f1dda013c54b8021116a1254244848109e2351c0518cc8809f3bb451f8ebd0a3a098429a81e5000a0c6c1c98ff31bd6013a028c04b1d7a1474130853503ca001418d897700de21943d38deb00a215a420f87f706ad010606d80030082024204ec9310c2e26ca020c029000601f406d806704fd00f6025802901b600f410681e703da010415382c3152e1d140018a3f05523f3406c81932229010601e8029039e01040e681e7041a036c04e82c3152e000c51f80f703d63a7c2d59033076a017c05f409d80ea00f606d803d110e02160db89a0807b010401e8111010a15f40028003013a1cac39383410ce209840dc80db01622b1405640b180ce265a056c02901b6) (q (ReplayFast.packedGroup 6 0x8541468ad90ad2159c7118005083e3af451d80051dda06d2003c001000605f4004800d002602340038001000a085429a801102f9001e000818702fa09d4309803d0206010c00385090182139401e877d00b203740bd800f0b4e002c217818900d2126c8f04013800200f43be8187005a02b43bc80e7007e06241518013000201b2009c56d00621df41b7904305d60212006c001001a061a008c001042a27dc10c400d800205f42d582aa80130004001808d000209bc0028a3b077601da003cbf304ad00161138001802600040048005001a001c001803703d2004407581ed157a013c6674007802600040f8800d041a0024003860d03ce004400181ed185607a416187450d4e0122008c0010012001c12481cf0c3611140ee400d800e00240088001000a01d40e6862103ba000c11881ed15e6079c026822f03de00340f4401180060004002800915e6079c01e8231000e09240e7861b03da0774031817303d1000600a8001002e004c0088035000500560008015002f005c01d800680030024002800115e60062000c01b0022310c0028091002e004c000401980120eec001800d001200442f1801900fa19c40b580788037004401180088023005c00380110142021a008c017000e00440884017802e0024003860d012e285400284310d32028c00990db008e03a405e801b1eb6409a00dc4450011005e0028017003e000a00bc01b0006005c01783410e5214d4158853b069e219c4d080571335006e00280df000614d41a0801795260022008ce4b0013001c0028009000600440f586170c2a07340ee81ed002e14b401b81e8802300140048003000e004c0088033003601048ea80008037027c00440118006006c29a8011000a01d4009802a802f004404b801713fa019a00dc005001200cc008801300ea025c003860d004a005c03390db21060cb41d98e6b1bea1b2426d801b0e4e19c461e8707056e409a00dc0030a5601f42b9808e801300440038005001207ac0f38617039a01d40748277004d002600480110042002400880130006006c01a8024805713b405791d501e5009600382131331006e00880e9012e001c306801700ce17740578403001213bc0154017800e18340028051008e0092004c0070022001403a8003008214d401c83bb063613b40048017017213ac395801b0e4d00e60088005003b01d401c4011800e004403980a11476001c32680030a6a22b4275851d1d7a0b3c24485c704c222d2008c007039e183c0f54007803a0044003801301060264143822b1eb5004602a81ed0022000c0038013000a00740228037157a0894027c047009d0116009805503e207b40028011006608bc0f58003145e0b2400e820d000e00dc0f480530a5a13ac201804501ea073202ac01d0026001400880550006001c51d805b01e602bc86d8157065a2664489896f133639ac35686ff00a6128c1f6806080b700440028335006e2aca02ac0330021007604f80118022001c02a801c8093012403f8a1303b206b404b80ec80ab188c0f681e704620014026822f000607bc0f48029801a017200ec01103d6079c0038005003a08341618b470e8a08bc353868502b10076009801103e207ac0f38007000a00f403a81cd04e6078c34280590006016c3be807103ba0ce415283eb03aa056c360401180be000c02a8007002228ec2df80290dfe00744d085350e4e13ac338826a803b019400e899a805300a44b7406581a6018610788d10f5d017e0088005000e0eec00185e30c4600a403c807100bb032c0414055800e008c008404d8d0a06e2011c0050026020c0e18099017609140f98287019a003c01e84c51be604a406a401d8a6a147475e80b709d500460118011000e004c026801d110e273449189d312fe16cc77686ad00be014c02a86ab0bde317425684270c4a197a02ac3ed083e234439387290a8e04d2029c01302ce0e3c0688053078d007600e800280a70cd4027c0af01e5007600385bf0a6a147475e81e504c200a477684eb0912007445a404d800a012e074803983ee02ec04140358a3a0cd46fe80f28047008c008802b85de2682011c00701d20044010c013050e02640414011802200561dd8014803712240494011947600444cc89a1000e001403a892d0776000c03b8deb132a01c44c08039203a1e9c0b088be8023004c48940098026248c48d81751239001e009801103e207b400280070066000c11781c10542073c04f8037041a07a416282250a5a106c10584ea800f00440e781ed002607c4003822f16ba08c401081cd0802006c11080b90012000a00dc0230022079c00d8007045e1e24013c2c30e89008e008801b041a079c51f8002804300440f3801b041a07b400981f1000e08bc07881cf16ba0a841188005063607f41618a970e8e018401083ed0fd608840b6834a804308c40b3814d20c2012a004c53709d9001e00881ed002607c400d820d039e08c4010857d0006341400381eb0d76392c0ee82a71f9a00240e680ef10ae108440b860b0fde091a004c01103da000c00d800703d6193410681e71c960a9c7e681cf03ba27dc51f823103fa0b0c3c782e31cb1001e00881ed002607c400d820d039e00840018d0503ce28fc32682310b562fdc71e851907ba0fd4388882d1016204c01181cd0012001c22f839108161c7c3418f06800f) (ReplayFast.packedGroup 3 0x2001c0018623005100060008005042a09bc5ad8001000e000c31180bd0ce200fc26886bb04ca05644834003800a000410a80030a6a1c9c0028001000e08540018535007e392c14b84ea800f0004002800700161d940048263006600fc45b8edd014d002e0008007000600cc01f826f18c60012004c09f000f0004005808d084a0024025800680170004002808d0006002c01f8c6304de061c12b8007019e09d400480710755002e003801d001300040028003014e085429a8009151e098a004c001000e033c13a818703c6023466a80a6800f00040018007030e0004131817d011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457864 : (runProg 6 (evenMask 217) (s2457864,get4 s2457864 0) p2457864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h44 h56 h58 h59 h61 h64 h91 h105 h107 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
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
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457864 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R (R Z1661 u41 41) u161 161),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R u6 Z1915 6),(R Z2776 u56 56)⟩,⟨⟨Z590,Z4011,Z590,Z590⟩,Z1414,(R u107 (R u105 Z2209 105) 107),(R u120 Z2904 120)⟩,⟨⟨Z772,(R Z4102 u106 106),Z772,Z772⟩,Z1532,Z2450,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3750,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,Z1746,Z2667⟩,⟨⟨(R u1 Z370 1),Z3953,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),Z1952,Z2796⟩,⟨⟨(R u6 Z650 6),Z4030,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2297 u41 41) u61 61) u173 173),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z808 1),(R Z4122 u106 106),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1552 27),Z2483,Z3378⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z1043,Z1812,Z2689⟩,⟨⟨Z443,Z3973,Z443,Z443⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z694 7),Z4050,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,Z2342,Z3231⟩,⟨⟨Z873,Z4150,Z873,Z873⟩,Z1595,Z2547,Z3427⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3913,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),Z1849,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z532,Z3991,Z532,Z532⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u120 Z2049 120),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z732 71),Z4083,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2386,Z3296⟩,⟨Z905,Z1627,(R Z2593 u122 122),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z972 u28 28) u148 148),Z1698,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3938,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R u120 Z2782 120)⟩,⟨⟨(R Z602 u5 5),Z4015,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1418,(R u107 Z2254 107),(R u120 Z2909 120)⟩,⟨⟨Z781,Z4107,Z781,Z781⟩,Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,(R Z1768 u43 43),Z2677⟩,⟨⟨(R u1 Z382 1),(R Z3957 u106 106),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1174,(R u7 Z1967 7),Z2817⟩,⟨⟨(R u70 Z664 70),Z4035,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R (R (R Z2302 u41 41) u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u65 Z830 65),(R Z4135 u109 109),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,Z2487,Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3898,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1053 u69 69),(R (R Z1824 u44 44) u164 164),Z2693⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3977,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2003 71),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z701 7),Z4055,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1492,Z2348,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨⟨Z882,Z4155,Z882,Z882⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2560,Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3918 u106 106),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),Z1857,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R Z3997 u109 109),(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R (R Z1320 u89 89) u122 122),Z2135,(R u120 Z2892 120)⟩,⟨⟨Z746,Z4088,Z746,Z746⟩,Z1514,Z2398,Z3300⟩,⟨(R u27 Z916 27),Z1631,Z2607,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3665,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R (R Z977 u28 28) u148 148),Z1707,Z2650⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3943,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2786⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z4020,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,(R Z1422 u91 91),(R u107 Z2258 107),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z789,Z4112,Z789,Z789⟩,(R u27 Z1541 27),Z2470,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z1778,Z2681⟩,⟨⟨Z424,Z3963,Z424,Z424⟩,(R u120 Z1196 120),(R u7 Z1974 7),Z2821⟩,⟨⟨(R u70 Z673 70),Z4040,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1479 u89 89) u125 125),Z2332,Z3198⟩,⟨⟨Z849,Z4140,Z849,Z849⟩,Z1575,(R u57 Z2497 57),Z3412⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3903,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),Z1829,Z2703⟩,⟨⟨(R u27 Z480 27),Z3981,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,Z2013,Z2845⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1497,Z2371,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z892,Z4160,Z892,Z892⟩,Z1616,(R (R Z2566 u58 58) u178 178),Z3471⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3924,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1100 70),(R Z1874 u5 5),Z2753⟩,⟨⟨Z559,Z4001,Z559,Z559⟩,(R u27 Z1339 27),(R (R (R Z2142 u41 41) u58 58) u170 170),(R u120 Z2896 120)⟩,⟨⟨Z755,(R Z4093 u109 109),Z755,Z755⟩,Z1519,(R u107 Z2415 107),(R u120 Z3304 120)⟩,⟨Z931,Z1636,(R (R Z2616 u59 59) u179 179),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3691,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z988,Z1718,Z2657⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3947,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u70 Z1947 70),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z642 6),Z4025,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1426 u91 91),Z2268,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z800 1),(R Z4117 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1546 27),Z2474,Z3372⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z1034,Z1799,(R u120 Z2685 120)⟩,⟨⟨Z434,Z3967,Z434,Z434⟩,(R u120 Z1204 120),(R u71 Z1988 71),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z679 70),Z4045,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1483,Z2337,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z860,Z4145,Z860,Z860⟩,(R Z1586 u91 91),(R u57 Z2505 57),Z3420⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3907,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),Z1839,Z2710⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3987,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1286,(R Z2035 u56 56),Z2850⟩,⟨⟨(R u71 Z723 71),Z4078,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,(R (R Z2380 u106 106) u109 109),(R u120 Z3292 120)⟩,⟨⟨Z898,Z4167,Z898,Z898⟩,Z1622,(R (R Z2589 u113 113) u122 122),Z3491⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3928,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2761⟩,⟨⟨Z577,Z4005,Z577,Z577⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u107 (R u105 Z2200 105) 107),(R u120 Z2900 120)⟩,⟨⟨Z763,Z4097,Z763,Z763⟩,Z1525,(R u107 Z2427 107),(R u120 Z3308 120)⟩,⟨(R Z949 u91 91),(R u1 Z1644 1),(R (R Z2620 u59 59) u179 179),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,Z957,Z1693,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z309 71),Z3935,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),(R u6 Z1918 6),(R Z2777 u56 56)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,Z1415,(R u107 (R u105 Z2211 105) 107),(R u120 Z2906 120)⟩,⟨⟨Z775,(R Z4104 u109 109),Z775,Z775⟩,Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3753,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,Z1749,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z373 1),Z3954,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,Z1958,Z2797⟩,⟨⟨(R u6 Z651 6),Z4031,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3158⟩,⟨⟨(R Z814 u145 145),(R Z4132 u109 109),(R Z814 u145 145),(R Z814 u145 145)⟩,(R u27 Z1553 27),Z2484,Z3380⟩⟩,⟨⟨⟨Z188,Z3868,Z188,Z188⟩,Z1045,(R (R Z1820 u44 44) u164 164),(R u120 Z2690 120)⟩,⟨⟨Z446,Z3974,Z446,Z446⟩,(R u57 Z1225 57),(R u71 Z1999 71),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z695 7),Z4051,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,Z2343,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z875,Z4151,Z875,Z875⟩,Z1601,Z2548,Z3428⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3914,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1850,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z538,Z3992,Z538,Z538⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,Z1511,Z2390,Z3297⟩,⟨(R u27 Z907 27),Z1628,Z2594,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u28 28) u148 148),Z1701,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3940,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u6 Z1925 6),(R u120 Z2783 120)⟩,⟨⟨(R Z604 u5 5),Z4016,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1419,(R u107 Z2255 107),(R u120 Z2910 120)⟩,⟨⟨Z784,Z4108,Z784,Z784⟩,Z1538,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3773,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,(R Z1771 u43 43),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z385 1),(R Z3958 u106 106),(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1186 u56 56),(R u7 Z1968 7),Z2818⟩,⟨⟨(R u70 Z667 70),Z4036,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1476 u89 89) u125 125),Z2329,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4137 u109 109),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1564,(R u57 Z2490 57),Z3386⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3900,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1054 u69 69),(R (R Z1825 u44 44) u164 164),Z2697⟩,⟨⟨Z474,Z3978,Z474,Z474⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2004 71),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z703 7),Z4056,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,Z2351,Z3247⟩,⟨⟨Z884,Z4156,Z884,Z884⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3921 u109 109),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),Z1860,(R Z2750 u125 125)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z3998 u109 109),(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R Z1321 u122 122),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u120 Z2893 120)⟩,⟨⟨Z749,Z4089,Z749,Z749⟩,Z1516,(R Z2404 u43 43),(R u120 Z3301 120)⟩,⟨Z921,Z1633,Z2610,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z978,Z1710,Z2651⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3944,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z2787⟩,⟨⟨Z633,(R Z4021 u106 106),Z633,Z633⟩,(R Z1423 u91 91),(R u107 Z2259 107),Z3052⟩,⟨⟨Z792,(R (R Z4114 u106 106) u109 109),Z792,Z792⟩,Z1543,Z2471,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),(R u107 Z1780 107),Z2682⟩,⟨⟨Z425,Z3964,Z425,Z425⟩,(R u120 Z1198 120),(R u7 Z1976 7),Z2823⟩,⟨⟨(R u70 Z674 70),Z4041,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1480 u89 89) u125 125),Z2334,Z3204⟩,⟨⟨Z854,Z4141,Z854,Z854⟩,Z1576,(R u57 Z2499 57),Z3413⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3904,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1065 6),Z1831,Z2704⟩,⟨⟨(R u27 Z486 27),Z3982,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1274,Z2016,Z2846⟩,⟨⟨(R u71 Z717 71),Z4061,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,(R (R Z2376 u106 106) u109 109),(R Z3261 u125 125)⟩,⟨⟨Z894,Z4161,Z894,Z894⟩,Z1618,(R (R Z2567 u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3925,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1102 70),(R Z1875 u5 5),Z2758⟩,⟨⟨Z574,Z4002,Z574,Z574⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2897 120)⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,Z1520,Z2416,(R u120 Z3305 120)⟩,⟨Z937,Z1637,(R Z2617 u179 179),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3696,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z989,Z1731,Z2661⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3948,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R u70 Z1949 70),(R u120 Z2792 120)⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,Z2269,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z802 1),(R Z4118 u106 106),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1547 27),Z2476,Z3373⟩⟩,⟨⟨⟨Z162,Z3824,Z162,Z162⟩,Z1037,Z1800,(R u120 Z2686 120)⟩,⟨⟨Z437,Z3968,Z437,Z437⟩,(R u120 Z1207 120),(R u71 Z1991 71),(R u120 Z2833 120)⟩,⟨⟨Z686,Z4046,Z686,Z686⟩,Z1484,Z2339,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z863,Z4146,Z863,Z863⟩,Z1587,(R u57 Z2506 57),Z3422⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3908,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),Z1846,Z2712⟩,⟨⟨Z527,Z3988,Z527,Z527⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u120 Z2043 120),Z2858⟩,⟨⟨(R u71 Z726 71),(R Z4079 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2382,Z3293⟩,⟨(R u27 Z900 27),Z1624,(R Z2590 u113 113),Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3929,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R (R (R Z1904 u69 69) u97 97) u109 109),Z2762⟩,⟨⟨Z578,Z4006,Z578,Z578⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u107 Z2201 107),(R u120 Z2901 120)⟩,⟨⟨Z768,Z4099,Z768,Z768⟩,Z1526,(R Z2432 u109 109),Z3309⟩,⟨(R Z950 u91 91),(R u1 Z1647 1),Z2627,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,Z958,Z1695,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z310 71),Z3936,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),(R u6 Z1921 6),(R u120 Z2780 120)⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,Z1416,(R u107 Z2214 107),(R u120 Z2907 120)⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,Z1534,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3319⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,Z1001,Z1752,Z2675⟩,⟨⟨(R u1 Z376 1),Z3955,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,(R u7 Z1962 7),Z2804⟩,⟨⟨(R u6 Z653 6),Z4032,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2300 u61 61) u173 173),Z3178⟩,⟨⟨(R u65 Z821 65),(R Z4133 u109 109),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1558,Z2485,Z3382⟩⟩,⟨⟨⟨Z189,Z3896,Z189,Z189⟩,Z1048,(R (R Z1821 u44 44) u164 164),(R u120 Z2691 120)⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R u57 Z1226 57),(R u71 Z2000 71),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z697 7),(R Z4052 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2345,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z876,Z4152,Z876,Z876⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2551,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3916,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1851,Z2729⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z3993 u106 106),(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R (R Z1318 u89 89) u122 122),(R u120 Z2054 120),(R u120 Z2890 120)⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,Z1512,Z2392,(R u120 Z3298 120)⟩,⟨(R u27 Z909 27),Z1629,Z2598,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u28 28) u148 148),Z1704,Z2647⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3941,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2784⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,Z1420,(R u107 Z2256 107),(R u120 Z2911 120)⟩,⟨⟨Z786,Z4110,Z786,Z786⟩,(R u27 Z1539 27),Z2464,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3810,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1013,(R Z1772 u43 43),(R u120 Z2679 120)⟩,⟨⟨(R (R Z391 u41 41) u137 137),(R Z3961 u109 109),(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R Z1187 u56 56),(R u7 Z1971 7),Z2819⟩,⟨⟨(R u70 Z668 70),(R Z4037 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1477 u89 89) u125 125),Z2330,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨Z845,(R Z4138 u109 109),Z845,Z845⟩,Z1569,(R u57 Z2493 57),Z3388⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,Z1826,Z2700⟩,⟨⟨Z475,Z3979,Z475,Z475⟩,(R u57 Z1234 57),Z2005,Z2843⟩,⟨⟨(R u7 Z704 7),Z4057,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1494,Z2354,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z886,Z4157,Z886,Z886⟩,Z1614,(R (R Z2563 u58 58) u178 178),Z3469⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3922 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),Z1866,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z554,Z3999,Z554,Z554⟩,(R u27 Z1333 27),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u120 Z2894 120)⟩,⟨⟨Z751,Z4090,Z751,Z751⟩,Z1517,(R u107 Z2413 107),Z3302⟩,⟨Z925,Z1634,Z2613,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3689,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z979,Z1715,Z2655⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3945,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2788⟩,⟨⟨(R u6 Z638 6),(R Z4023 u109 109),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1424 u91 91),Z2266,Z3097⟩,⟨⟨(R u1 Z795 1),(R Z4115 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1544,Z2472,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),(R u107 Z1789 107),Z2683⟩,⟨⟨Z431,Z3965,Z431,Z431⟩,Z1200,(R u7 Z1977 7),Z2824⟩,⟨⟨(R u70 Z676 70),Z4042,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2335,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z856,Z4142,Z856,Z856⟩,(R Z1581 u91 91),(R u57 Z2502 57),Z3415⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1067 6),Z1833,Z2706⟩,⟨⟨(R Z496 u43 43),Z3983,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1275,Z2022,Z2847⟩,⟨⟨(R u71 Z720 71),Z4062,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,(R (R Z2377 u106 106) u109 109),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z896,Z4165,Z896,Z896⟩,Z1620,Z2586,Z3475⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3926,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1881,Z2759⟩,⟨⟨Z575,Z4003,Z575,Z575⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u107 (R u105 Z2197 105) 107),(R u120 Z2898 120)⟩,⟨⟨Z760,Z4095,Z760,Z760⟩,Z1522,Z2418,Z3306⟩,⟨(R Z945 u91 91),Z1638,(R (R Z2618 u59 59) u179 179),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3742,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z994,(R (R Z1741 u97 97) u106 106),Z2662⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3951,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R u70 Z1950 70),(R u120 Z2793 120)⟩,⟨⟨(R u6 Z647 6),Z4027,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,Z2280,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),(R Z4120 u106 106),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2479,Z3375⟩⟩,⟨⟨⟨Z163,Z3825,Z163,Z163⟩,Z1039,Z1803,Z2687⟩,⟨⟨Z440,Z3969,Z440,Z440⟩,Z1210,(R u71 Z1993 71),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z688 7),Z4047,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1485,Z2340,(R Z3210 u122 122)⟩,⟨⟨Z866,Z4147,Z866,Z866⟩,Z1589,Z2511,Z3424⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3911,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),Z1847,Z2713⟩,⟨⟨Z528,Z3989,Z528,Z528⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u120 Z2045 120),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z727 71),(R Z4081 u109 109),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2384,Z3294⟩,⟨Z902,Z1625,(R (R Z2591 u113 113) u122 122),Z3500⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3930,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),Z1905,Z2770⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,Z1412,(R u107 Z2205 107),(R u120 Z2902 120)⟩,⟨⟨Z769,Z4100,Z769,Z769⟩,Z1528,Z2435,(R u120 Z3310 120)⟩,⟨Z951,(R u1 Z1650 1),Z2630,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,Z963,Z1696,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z311 71),Z3937,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),(R u6 Z1923 6),(R u120 Z2781 120)⟩,⟨⟨(R Z601 u5 5),Z4014,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,(R (R u107 Z2221 107) u123 123),(R u120 Z2908 120)⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,(R u27 Z1535 27),(R (R Z2459 u64 64) u176 176),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,Z1758,Z2676⟩,⟨⟨(R u1 Z379 1),Z3956,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1168,(R u7 Z1965 7),Z2806⟩,⟨⟨(R u70 Z661 70),Z4034,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2301 u41 41) u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u65 Z824 65),(R Z4134 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,Z2486,Z3384⟩⟩,⟨⟨⟨Z190,Z3897,Z190,Z190⟩,(R Z1051 u69 69),(R (R Z1823 u44 44) u164 164),(R u120 Z2692 120)⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3976,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2002 71),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z700 7),(R Z4054 u109 109),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2346,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z880,Z4153,Z880,Z880⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2553,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3917 u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R Z3994 u106 106),(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),Z2059,(R u120 Z2891 120)⟩,⟨⟨Z745,Z4087,Z745,Z745⟩,Z1513,Z2396,(R u120 Z3299 120)⟩,⟨(R u27 Z913 27),Z1630,Z2601,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z976 u28 28) u148 148),Z1705,Z2649⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2785⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4019,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1421,(R u107 Z2257 107),(R u57 Z2927 57)⟩,⟨⟨Z787,Z4111,Z787,Z787⟩,(R u27 Z1540 27),Z2469,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3816,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R u107 Z1777 107),(R u120 Z2680 120)⟩,⟨⟨Z421,(R Z3962 u109 109),Z421,Z421⟩,Z1194,(R u7 Z1973 7),Z2820⟩,⟨⟨(R u70 Z670 70),(R Z4039 u109 109),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2331,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z847,(R Z4139 u109 109),Z847,Z847⟩,Z1570,(R u57 Z2496 57),Z3390⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3902,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1060 6),Z1827,Z2701⟩,⟨⟨(R u27 Z477 27),Z3980,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1235 57),Z2011,Z2844⟩,⟨⟨(R u7 Z706 7),Z4058,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1496,Z2369,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z889,Z4159,Z889,Z889⟩,Z1615,(R (R Z2565 u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3923,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1099 70),Z1869,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,(R u27 Z1336 27),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u120 Z2895 120)⟩,⟨⟨Z752,(R Z4091 u106 106),Z752,Z752⟩,Z1518,(R u107 Z2414 107),Z3303⟩,⟨Z928,Z1635,(R (R Z2615 u59 59) u179 179),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3690,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z982,Z1716,Z2656⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3946,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R u70 Z1946 70),(R u120 Z2790 120)⟩,⟨⟨(R u6 Z641 6),Z4024,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1425 u91 91),Z2267,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),(R Z4116 u106 106),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1545 27),Z2473,Z3355⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,(R Z1028 u5 5),(R Z1795 u97 97),(R u120 Z2684 120)⟩,⟨⟨Z433,Z3966,Z433,Z433⟩,(R u120 Z1202 120),(R u7 Z1978 7),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z677 70),Z4043,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,Z2336,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z858,Z4144,Z858,Z858⟩,(R Z1585 u91 91),(R u57 Z2503 57),Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3906,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),Z1835,Z2707⟩,⟨⟨(R u107 Z507 107),Z3984,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1277,(R Z2034 u56 56),Z2849⟩,⟨⟨(R u71 Z721 71),Z4077,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1502,(R (R Z2378 u106 106) u109 109),Z3291⟩,⟨⟨Z897,Z4166,Z897,Z897⟩,Z1621,(R (R Z2588 u113 113) u122 122),Z3489⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3927,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2760⟩,⟨⟨Z576,Z4004,Z576,Z576⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u107 (R u105 Z2198 105) 107),(R u120 Z2899 120)⟩,⟨⟨Z761,Z4096,Z761,Z761⟩,Z1523,(R u107 Z2425 107),(R u120 Z3307 120)⟩,⟨(R Z948 u91 91),Z1639,(R (R Z2619 u59 59) u179 179),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3746,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,(R (R Z1744 u97 97) u106 106),Z2663⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3952,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1951 70),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z648 6),Z4029,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1440,Z2285,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z806 1),(R Z4121 u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,Z2482,Z3376⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,Z1041,Z1806,Z2688⟩,⟨⟨Z442,Z3970,Z442,Z442⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1994 71),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,Z2341,Z3211⟩,⟨⟨Z868,Z4148,Z868,Z868⟩,Z1590,Z2541,Z3425⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3912,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),Z1848,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2048,(R u120 Z2887 120)⟩,⟨⟨(R u71 Z729 71),Z4082,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2385,(R u120 Z3295 120)⟩,⟨(R u27 Z903 27),Z1626,(R (R Z2592 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2771⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,Z1413,(R u107 (R u105 Z2207 105) 107),(R u120 Z2903 120)⟩,⟨⟨Z771,Z4101,Z771,Z771⟩,Z1531,Z2439,Z3313⟩,⟨Z952,(R u1 Z1653 1),Z2639,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457864 ok2457864)
