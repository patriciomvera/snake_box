import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2011105 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422862408) (lf 286739) (lf 286739)) (lf 7315267629) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 1187977) (lf 14227767313) (lf 1187977) (lf 1187977)) (lf 105015642742935) (lf 1540282755446358038) (lf 208915598639164)) (node (node (lf 50031738740763) (lf 125356540198966) (lf 50031738740763) (lf 50031738740763)) (lf 69823216705583) (lf 8523604059) (lf 3195163)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (lf 56630687883331) (lf 127558852591782) (lf 3506533))) (node (node (node (lf 565253) (lf 16912523388) (lf 565253) (lf 565253)) (lf 3154468903) (lf 14027448523) (lf 69826438324303)) (node (node (lf 46730922074131) (lf 17046839422) (lf 46730922074131) (lf 46730922074131)) (lf 8120606745) (lf 136903762026697) (lf 17114587327)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 4228358193) (lf 140202699579551) (lf 3359035)) (node (lf 125905692565667) (lf 8486466157489772093574) (lf 1117020816129425608) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 13422878792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 7583965257) (lf 140203773485263)) (node (node (lf 7822230218758660702340) (lf 12080021544) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015911211163) (lf 122060556427418) (lf 3219847)) (node (node (lf 1302559) (lf 128657088397396) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 6778806307) (lf 3457353)) (node (lf 127005875298467) (lf 7969930299079227113608) (lf 62129722712165) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 16912449543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1532051) (lf 1531270608053633044) (lf 16175194349)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 68725718556701) (lf 3244301)) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (lf 125908377182403) (lf 129757943210180) (lf 3473751)) (node (lf 102816082665643) (lf 981897982156300482) (lf 139104396091627) (lf 1105925)))) (node (node (node (node (lf 1597573) (lf 14362386518) (lf 1597573) (lf 1597573)) (lf 11611234469) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 1543675923) (lf 15302008932) (lf 1543675923) (lf 1543675923)) (lf 3691421721) (lf 122609976533143) (lf 16980484285)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 105015911309471) (lf 6376054815) (lf 3490079)) (node (node (lf 1351843) (lf 138554572243056) (lf 1351843) (lf 1351843)) (lf 98531217821735768159698950) (lf 136904835916005) (lf 3457383))) (node (node (node (lf 1613957) (lf 1187975) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 14966972619) (lf 132507192090855)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 8120508441) (lf 1117012018962530504) (lf 17114833137)) (node (node (lf 85837127663781805736280084) (lf 119860189937736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 499745) (lf 1144036915530023070) (lf 3522881)) (node (lf 1026915284114751620) (lf 1477220814650114056) (lf 61030211084363) (lf 3391859))) (node (node (node (lf 9887797121271134814212) (lf 14362402902) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703081) (lf 1080978823225868432) (lf 9372026984762366017742)) (node (node (lf 47830836387863) (lf 14227767336) (lf 47830836387863) (lf 47830836387863)) (lf 4094124085) (lf 1810525) (lf 3326211)) (node (node (lf 2080595991) (lf 139652204838996) (lf 2080595991) (lf 2080595991)) (lf 55531042021443) (lf 7181459491) (lf 3260747)) (node (lf 1035927981061849222) (lf 1663051) (lf 59930565189709) (lf 3416479))) (node (node (node (lf 1302663) (lf 10200743953) (lf 1302663) (lf 1302663)) (lf 33538661720085) (lf 121510599237781) (lf 16175145169)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (lf 139100905971869) (lf 139103053766861) (lf 3162383)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 125908377247941) (lf 1062977070777794724) (lf 3318163)) (node (lf 129204361715875) (lf 7315497035) (lf 130307900350669) (lf 1187973)))) (node (node (node (node (lf 1335443) (lf 15435874309) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 6376005711) (lf 62129856929839)) (node (node (lf 10109185061857406386195) (lf 15704662122) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 3691323417) (lf 999917878962077846) (lf 69826438225983)) (node (node (lf 120409073901723) (lf 116560715481146) (lf 120409073901723) (lf 120409073901723)) (lf 140200551833775) (lf 69825364418639) (lf 3326245)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 127008023060679) (lf 136904835915977) (lf 3441003))) (node (node (node (lf 319495) (lf 1105960) (lf 319495) (lf 319495)) (lf 16040468655) (lf 16040845519) (lf 140203907735783)) (node (node (lf 117108257235091) (lf 119856968712216) (lf 117108257235091) (lf 117108257235091)) (lf 1414163272302936090) (lf 1794139) (lf 139654890193136)) (node (node (lf 14832345243) (lf 131954818023496) (lf 14832345243) (lf 14832345243)) (lf 4765294659) (lf 193520355475536) (lf 3342661)) (node (lf 56628003282983) (lf 128106595147973) (lf 109411845445267746617638954) (lf 3539315))) (node (node (node (lf 1286277) (lf 15435874311) (lf 1286277) (lf 1286277)) (lf 1499317) (lf 5704933395) (lf 9372026984762097385646)) (node (node (lf 47832447049751) (lf 15435874344) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 6241869853) (lf 3482023)) (node (node (lf 6375596055) (lf 128657222615126) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 1603340847750594596) (lf 3375445)) (node (lf 1400875) (lf 12175328513094859710530) (lf 62129722662989) (lf 3539325))) (node (node (node (lf 1695903) (lf 12080021521) (lf 1695903) (lf 1695903)) (lf 12148056213) (lf 120960776315028) (lf 24831082578)) (node (node (lf 972865490711134356) (lf 136351522422836) (lf 972865490711134356) (lf 972865490711134356)) (lf 1135011022027194524) (lf 1135028616763703500) (lf 3293455)) (node (node (lf 270365) (lf 138553766936676) (lf 270365) (lf 270365)) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3473761)) (node (lf 1053937981860438178) (lf 7315497029) (lf 139104396091621) (lf 1089576)))) (node (node (node (node (lf 1089541) (lf 16107217008) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 7449731147) (lf 69826572574799)) (node (node (lf 10403111059) (lf 16644186232) (lf 10403111059) (lf 10403111059)) (lf 434201) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 1144019321196298398) (lf 122610245099679) (lf 3195179)) (node (lf 55528894308389) (lf 127008023109831) (lf 136905372803273) (lf 3309935))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 7583965263) (lf 140203907735727)) (node (node (lf 117110136316053) (lf 131951596797976) (lf 117110136316053) (lf 117110136316053)) (lf 12685107371) (lf 122610379350171) (lf 16913465584)) (node (node (lf 12684861589) (lf 117661971955796) (lf 12684861589) (lf 12684861589)) (lf 6644359235) (lf 193520221159456) (lf 3342663)) (node (lf 88858040197222780681601030) (lf 128107132035269) (lf 1071986469458493610) (lf 3424633))) (node (node (node (lf 1679517) (lf 16107044871) (lf 1679517) (lf 1679517)) (lf 1532087) (lf 1744981) (lf 1657386792662171696)) (node (node (lf 100615985504407) (lf 16912449576) (lf 100615985504407) (lf 100615985504407)) (lf 8389107757) (lf 6241820701) (lf 3178761)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 117111478853827) (lf 130307766132933) (lf 3490133)) (node (lf 58827831894059) (lf 129207314784459) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 3691307031) (lf 52232641470535) (lf 16712007896)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 8523341879) (lf 1135028616360984732) (lf 3326229)) (node (node (lf 88521290481808) (lf 136354877866086) (lf 88521290481808) (lf 88521290481808)) (lf 47834058006599) (lf 128108608413863) (lf 3375461)) (node (lf 3288703019) (lf 14832738507) (lf 139104396091565) (lf 12214902838))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 1319057) (lf 14228267092) (lf 1319057) (lf 1319057)) (lf 104465886920854) (lf 1540278906820018198) (lf 1711436585126035516)) (node (node (lf 50031738707987) (lf 126456051843126) (lf 50031738707987) (lf 50031738707987)) (lf 69823216705567) (lf 6376087583) (lf 3244315)) (node (node (lf 6644129827) (lf 138554169589866) (lf 6644129827) (lf 6644129827)) (lf 56630687948871) (lf 1071984270166769830) (lf 3359079))) (node (node (node (lf 1122437) (lf 17046683653) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 14966989007) (lf 69826438291535)) (node (node (lf 46731190509587) (lf 10200875032) (lf 46731190509587) (lf 46731190509587)) (lf 335897) (lf 119311307448473) (lf 140203773386943)) (node (node (lf 6241394717) (lf 139650460008506) (lf 6241394717) (lf 6241394717)) (lf 4228358177) (lf 1144036915530088654) (lf 3391803)) (node (lf 125906229436579) (lf 1646665) (lf 1117024664621465800) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 14227767303) (lf 684626317392527492) (lf 684626317392527492)) (lf 7583703087) (lf 101553901283135817486237712) (lf 140203773485231)) (node (node (lf 7822230220957683957892) (lf 12214255656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550758555) (lf 999920078253801626) (lf 3227907)) (node (node (lf 2214846491) (lf 131955623329876) (lf 2214846491) (lf 2214846491)) (lf 111063963566275) (lf 7181492323) (lf 3162443)) (node (lf 127005875364007) (lf 8560226109437932765320) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 1302673) (lf 16912539772) (lf 1302673) (lf 1302673)) (lf 837769598329962642) (lf 12544200348022960848916) (lf 16175194345)) (node (node (lf 6715326495144419672198) (lf 116560312827956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021037) (lf 121510733455565) (lf 3260685)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 129757943210148) (lf 3490135)) (node (lf 129204361732267) (lf 1053955576194228418) (lf 132507057873101) (lf 1089543)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 1695823) (lf 62129856929895)) (node (node (lf 1812111379) (lf 15435874321) (lf 1812111379) (lf 1812111379)) (lf 450601) (lf 122060287959238) (lf 16980353213)) (node (node (lf 120407060603027) (lf 138550679928886) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866551) (lf 8523604047) (lf 3178789)) (node (node (lf 11476983971) (lf 139654083887216) (lf 11476983971) (lf 11476983971)) (lf 118210990497987) (lf 128108608659657) (lf 3506535))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 16040714443) (lf 140203907735787)) (node (node (lf 46732801187861) (lf 109961363914776) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 977398781112287384) (lf 17114800369)) (node (node (lf 10805813403) (lf 125357748158536) (lf 10805813403) (lf 10805813403)) (lf 401441) (lf 1144036915261587614) (lf 3547567)) (node (lf 1026919682161262724) (lf 1477224663142154248) (lf 61030076801099) (lf 3424627))) (node (node (node (lf 1286289) (lf 14630838362) (lf 1286289) (lf 1286289)) (lf 132503030849709) (lf 5839167571) (lf 9372026984762366017710)) (node (node (lf 47832447000599) (lf 14362001448) (lf 47832447000599) (lf 47832447000599)) (lf 4094124077) (lf 6241869909) (lf 3350935)) (node (node (lf 4228112411) (lf 119861129461846) (lf 4228112411) (lf 4228112411)) (lf 46734412161093) (lf 1876069) (lf 3342667)) (node (lf 26940786663461) (lf 58829979623499) (lf 68726792478797) (lf 3441021))) (node (node (node (lf 1433735) (lf 10201735192) (lf 1433735) (lf 1433735)) (lf 1387141674136010772) (lf 119311307415701) (lf 16175145137)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (lf 851282596235411612) (lf 139103053766813) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 128658162139236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7822338331541218279556) (lf 1892455) (lf 3375457)) (node (lf 129205167055019) (lf 5436448837) (lf 130307900350637) (lf 10200743941)))) (node (node (node (node (lf 1597587) (lf 15436128358) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 7449747535) (lf 69826572574823)) (node (node (lf 10134659219) (lf 16107044881) (lf 10134659219) (lf 10134659219)) (lf 8120623145) (lf 122060220711062) (lf 210015244632158)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 140200551833759) (lf 69825364418591) (lf 3211559)) (node (lf 55528088969251) (lf 118211393151171) (lf 136905372803301) (lf 3457387))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (lf 11745452199) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 117110136283283) (lf 125354526933016) (lf 117110136283283) (lf 117110136283283)) (lf 1414164371814563866) (lf 12765570287955625001034) (lf 17047716088)) (node (node (lf 10805813397) (lf 136352864600136) (lf 10805813397) (lf 10805813397)) (lf 5033730115) (lf 193520355475488) (lf 3162439)) (node (lf 56628540153895) (lf 110514274869385) (lf 131407411765419) (lf 3252619))) (node (node (node (lf 1417349) (lf 15436144742) (lf 1417349) (lf 1417349)) (lf 1532085) (lf 6107619411) (lf 1974385)) (node (node (lf 84022336846697872777953286) (lf 15704342568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570860077) (lf 68725718605909) (lf 3514795)) (node (node (lf 6375858207) (lf 131955757547606) (lf 6375858207) (lf 6375858207)) (lf 97926090784102505085681668) (lf 1603336999258325028) (lf 3391829)) (node (lf 32438747504683) (lf 113813212455107) (lf 62129722662957) (lf 3359103))) (node (node (node (lf 1695919) (lf 12080783412) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 118761551593620) (lf 2039929)) (node (node (lf 972861642219094152) (lf 138550545711156) (lf 972861642219094152) (lf 972861642219094152)) (lf 1564735) (lf 995415378645057692) (lf 3326223)) (node (node (lf 270361) (lf 139653278580836) (lf 270361) (lf 270361)) (lf 8412670172896167501956) (lf 1612349146650951718) (lf 3490145)) (node (lf 1053944578930204834) (lf 7315628109) (lf 132507057823949) (lf 12080021509)))) (node (node (node (node (lf 73733) (lf 16643981317) (lf 73733) (lf 73733)) (lf 3288719403) (lf 6375989319) (lf 69826572574767)) (node (node (lf 1237139) (lf 16912449553) (lf 1237139) (lf 1237139)) (lf 991285) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 1946378261) (lf 128655343566906) (lf 1946378261) (lf 1946378261)) (lf 1144019321196232862) (lf 140202699612367) (lf 3309867)) (node (lf 55528894341157) (lf 7896134315035445444742) (lf 9150666052579048063176) (lf 3375473))) (node (node (node (lf 1630343) (lf 12482723847) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 5436448841) (lf 140203773485287)) (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (lf 12685107355) (lf 121510733373595) (lf 3162371)) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (lf 6644392003) (lf 6913040483) (lf 3375433)) (node (lf 88859811084653856798556166) (lf 128107668906181) (lf 129758144315562) (lf 3449251))) (node (node (node (lf 1679533) (lf 16107233392) (lf 1679533) (lf 1679533)) (lf 1499299) (lf 46734814781461) (lf 13577312605488510795824)) (node (node (lf 118208171548823) (lf 17046683688) (lf 118208171548823) (lf 118208171548823)) (lf 8389107741) (lf 8389369933) (lf 3227913)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (lf 125907571876035) (lf 130307766132901) (lf 3359063)) (node (lf 58827831861283) (lf 120410416439491) (lf 68726792429613) (lf 3473791))) (node (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 1396149973036613654) (lf 52232641372183) (lf 2072701)) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (lf 8523341871) (lf 1826911) (lf 3211543)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 56630151028807) (lf 131407143297191) (lf 3391845)) (node (lf 3020251173) (lf 15906480331) (lf 139104127590605) (lf 12482723845))))) (node (node (node (node (node (lf 1204357) (lf 14228168788) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 1450129) (lf 14362001425) (lf 1450129) (lf 1450129)) (lf 450613) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 10404224882845128286226) (lf 128655075131446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216672799) (lf 6376054863) (lf 3277083)) (node (node (lf 11208532131) (lf 139653681234026) (lf 11208532131) (lf 11208532131)) (lf 98530627489893313900199942) (lf 130857387475110) (lf 3408231))) (node (node (node (lf 1220741) (lf 17046741118) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 16040730831) (lf 69826438291503)) (node (node (lf 46732801122323) (lf 98966247473176) (lf 46732801122323) (lf 46732801122323)) (lf 991273) (lf 136903762026649) (lf 140203706269886)) (node (node (lf 4093878293) (lf 116561655005256) (lf 4093878293) (lf 4093878293)) (lf 516129) (lf 1004422578034032798) (lf 3522875)) (node (lf 125906229502117) (lf 44535120453701) (lf 1117024664621449416) (lf 3506545))) (node (node (node (lf 900799099506311300) (lf 14228185172) (lf 900799099506311300) (lf 900799099506311300)) (lf 62125695672361) (lf 1080978823360118928) (lf 140203773452495)) (node (node (lf 1237015) (lf 12482723880) (lf 1237015) (lf 1237015)) (lf 855787295844155546) (lf 120960977551514) (lf 3260675)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 6913024067) (lf 3195211)) (node (lf 819750800901554310) (lf 8560262138234951729288) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 1433745) (lf 17046683655) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 1531274456545656852) (lf 16175177961)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021021) (lf 139103053766869) (lf 3293453)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 125907840344261) (lf 127558718357668) (lf 3359067)) (node (lf 129204227498147) (lf 1679437) (lf 132507057873069) (lf 1106053)))) (node (node (node (node (lf 1335431) (lf 15301640197) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 5436465227) (lf 69826572574827)) (node (node (lf 5570207763) (lf 15436226662) (lf 5570207763) (lf 5570207763)) (lf 450585) (lf 122060287959190) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 8523603999) (lf 3227941)) (node (node (lf 1368227) (lf 138555109113976) (lf 1368227) (lf 1368227)) (lf 127007083520195) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 11879702695) (lf 14966972615) (lf 132507192090831)) (node (node (lf 83417800140907063963435012) (lf 116558433779736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1414164371881812010) (lf 1117012018962432152) (lf 16980582641)) (node (node (lf 10537361557) (lf 126457259802696) (lf 10537361557) (lf 10537361557)) (lf 1441185969645944864) (lf 6376104017) (lf 3178821)) (node (lf 1368103) (lf 1477224663142137864) (lf 13355938164705535475786) (lf 3473779))) (node (node (node (lf 1417361) (lf 15301640199) (lf 1417361) (lf 1417361)) (lf 131953275027600) (lf 6107603027) (lf 8855513644349823500462)) (node (node (lf 47830836371475) (lf 14630469672) (lf 47830836371475) (lf 47830836371475)) (lf 4094124061) (lf 6241869901) (lf 3416479)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 55530505183301) (lf 59930162520133) (lf 3211601)) (node (lf 2751782949) (lf 58829979607107) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 1695879) (lf 327697) (lf 1695879) (lf 1695879)) (lf 12685058213) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 720660063086346376) (lf 128654940913716) (lf 720660063086346376) (lf 720660063086346376)) (lf 1135011022429913260) (lf 139103053717709) (lf 3244303)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 8412634141899923931268) (lf 1612349146651181126) (lf 3408225)) (node (lf 129205167022243) (lf 6241787981) (lf 139104127639757) (lf 10201636888)))) (node (node (node (node (lf 1597603) (lf 15704342533) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 5302214727) (lf 62129856897103)) (node (node (lf 10403094675) (lf 16107315312) (lf 10403094675) (lf 10403094675)) (lf 8120623129) (lf 119311441764553) (lf 210015244632126)) (node (node (lf 837756402579759250) (lf 119859250413626) (lf 837756402579759250) (lf 837756402579759250)) (lf 860289795624386718) (lf 122610245099727) (lf 3227943)) (node (lf 55528894275619) (lf 127007486173379) (lf 132506789388489) (lf 3342701))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 1712209) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 12819341499) (lf 12765570287955625000986) (lf 17047716080)) (node (node (lf 12684894365) (lf 138551887888456) (lf 12684894365) (lf 12684894365)) (lf 6644342851) (lf 1585318752055590944) (lf 3211591)) (node (lf 56628540137507) (lf 128107668906183) (lf 130857723322570) (lf 3375481))) (node (node (node (lf 1679493) (lf 15704342535) (lf 1679493) (lf 1679493)) (lf 1482915) (lf 5839151171) (lf 62129856946225)) (node (node (lf 100615582834835) (lf 16107044904) (lf 100615582834835) (lf 100615582834835)) (lf 68723570860061) (lf 6241820749) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 136353804124246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 97926681079912863791333380) (lf 13134568224772871192612) (lf 3424597)) (node (lf 58827026571307) (lf 120410416455883) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 12214255633) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366241058964) (lf 120960574849172) (lf 3080313)) (node (node (lf 972865490711134344) (lf 139650057355316) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341815) (lf 1135028616763703452) (lf 3522835)) (node (node (lf 88521357631641) (lf 128658296356966) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 131407277777095) (lf 3514795)) (node (lf 1053944579064422562) (lf 14027432139) (lf 132507057823917) (lf 12080685108)))) (node (node (node (node (lf 172037) (lf 16644087928) (lf 172037) (lf 172037)) (lf 3288719399) (lf 7449731143) (lf 69826438324327)) (node (node (lf 1269907) (lf 16912621692) (lf 1269907) (lf 1269907)) (lf 3557105689) (lf 119311441666201) (lf 17114718431)) (node (node (lf 4093878299) (lf 131953878499386) (lf 4093878299) (lf 4093878299)) (lf 1144019320927797406) (lf 140202699612319) (lf 3424565)) (node (lf 88253503491431971867082756) (lf 8486430125394151096454) (lf 1117024664621465828) (lf 3408241))) (node (node (node (lf 1122313) (lf 12483354682) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 62127843418185) (lf 131407411994831)) (node (node (lf 6641530511650192507012) (lf 138548666662936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325099) (lf 122610245001371) (lf 3187075)) (node (node (lf 14832607389) (lf 125358553464916) (lf 14832607389) (lf 14832607389)) (lf 13356277955) (lf 7181475939) (lf 3408201)) (node (lf 100617059360931) (lf 128106595131529) (lf 130857655943338) (lf 3473785))) (node (node (node (lf 918828892453732484) (lf 16643981319) (lf 918828892453732484) (lf 918828892453732484)) (lf 1499283) (lf 1531274456545771588) (lf 1657386792661942320)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 68723570810925) (lf 8389369885) (lf 3178765)) (node (node (lf 14966595743) (lf 126458467762266) (lf 14966595743) (lf 14966595743)) (lf 117111747289283) (lf 128108474179749) (lf 3408215)) (node (lf 10994520702001000833058) (lf 129207314800843) (lf 110016382146554406048989228) (lf 3506559))) (node (node (node (lf 401425) (lf 13422362641) (lf 401425) (lf 401425)) (lf 12819292311) (lf 1540282755446358086) (lf 208915598770268)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 8523341855) (lf 6376087639) (lf 3277079)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 56630687899719) (lf 130857454854342) (lf 3424613)) (node (lf 7315234859) (lf 14027432133) (lf 139104127590573) (lf 12483338298))))) (node (node (node (node (node (lf 1335429) (lf 14362001413) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 15906611405) (lf 9298240007367613317292)) (node (node (lf 1712273) (lf 14630920282) (lf 1712273) (lf 1712273)) (lf 3691421737) (lf 12617996332616565440534) (lf 16980484317)) (node (node (lf 10404368998033204142098) (lf 131953610063926) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309487) (lf 8523604055) (lf 3490077)) (node (node (lf 11476967587) (lf 136355548954736) (lf 11476967587) (lf 11476967587)) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3424615))) (node (node (node (lf 1351813) (lf 1187847) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 100065759117336) (lf 46731190542357) (lf 46731190542357)) (lf 991257) (lf 136903761928345) (lf 17114833145)) (node (node (lf 6241624093) (lf 117661166649416) (lf 6241624093) (lf 6241624093)) (lf 4228259873) (lf 1144036915530088606) (lf 3350935)) (node (lf 810742502000967812) (lf 1477224663142154308) (lf 1925227) (lf 3359091))) (node (node (node (lf 630829) (lf 14362001415) (lf 630829) (lf 630829)) (lf 7583703085) (lf 1080978823360086160) (lf 140203773452463)) (node (node (lf 47830433718291) (lf 13422362664) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 122060489179290) (lf 3293443)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 46734143692867) (lf 6913024035) (lf 3244363)) (node (lf 1035923583015338118) (lf 8560262142083443769480) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 1695889) (lf 17046757502) (lf 1695889) (lf 1695889)) (lf 3557072917) (lf 121510599237829) (lf 16175177937)) (node (node (lf 7896026205551422750854) (lf 119858847760436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100905971885) (lf 121510733455517) (lf 3326221)) (node (node (lf 14966579351) (lf 139652607492186) (lf 14966579351) (lf 14966579351)) (lf 125908377215173) (lf 129757741613220) (lf 3391835)) (node (lf 129205167038635) (lf 5167996997) (lf 139104127639781) (lf 1187845)))) (node (node (node (node (lf 1597575) (lf 15301910628) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 5436465223) (lf 62129856929871)) (node (node (lf 1812127763) (lf 15704342545) (lf 1812127763) (lf 1812127763)) (lf 991287) (lf 118761685827734) (lf 2089087)) (node (node (lf 120407194820755) (lf 109963645616186) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866527) (lf 69825364451415) (lf 3309861)) (node (node (lf 1400995) (lf 139654620758136) (lf 1400995) (lf 1400995)) (lf 127007486189767) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 188423) (lf 327687) (lf 188423) (lf 188423)) (lf 12819243183) (lf 16040714439) (lf 132507192090799)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 1414164371881811994) (lf 1117012018828214424) (lf 139654890193136)) (node (node (lf 12684861595) (lf 128656283091016) (lf 12684861595) (lf 12684861595)) (lf 1597507) (lf 6376005665) (lf 3195205)) (node (lf 56627600613411) (lf 119310502125765) (lf 13355938164705535475754) (lf 3506547))) (node (node (node (lf 1679505) (lf 15301927012) (lf 1679505) (lf 1679505)) (lf 131953275011216) (lf 5704933443) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 15301640232) (lf 47832446984211) (lf 47832446984211)) (lf 8389107771) (lf 8389369947) (lf 3449251)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 55531042054213) (lf 1603340847750594628) (lf 3342673)) (node (lf 26940786647049) (lf 12175256455500821782594) (lf 68727060930661) (lf 3506557))) (node (node (node (lf 1433759) (lf 1187880) (lf 1433759) (lf 1433759)) (lf 12685058197) (lf 120960776315076) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 131953475846196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429913244) (lf 139103053717661) (lf 3260687)) (node (node (lf 270367) (lf 136354743648356) (lf 270367) (lf 270367)) (lf 8412670170696942895236) (lf 1612349146651181094) (lf 3440993)) (node (lf 837765199746654370) (lf 6241755205) (lf 139104127639725) (lf 327685)))) (node (node (node (node (lf 873787397950718084) (lf 15704563818) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 6375989323) (lf 62129856897071)) (node (node (lf 1220755) (lf 16643981329) (lf 1220755) (lf 1220755)) (lf 434217) (lf 136903762043093) (lf 210015244501054)) (node (node (lf 981886983952621714) (lf 125356808634426) (lf 981886983952621714) (lf 981886983952621714)) (lf 1144019321196298414) (lf 140202699612375) (lf 3309863)) (node (lf 55528357437477) (lf 127008023044291) (lf 136904835899593) (lf 3285391))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 5436465225) (lf 140203907735759)) (node (node (lf 117108525703317) (lf 128653061865496) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559963) (lf 122610379350219) (lf 17047683312)) (node (node (lf 14832378013) (lf 139651399532616) (lf 14832378013) (lf 14832378013)) (lf 5033746499) (lf 193520355377184) (lf 3227975)) (node (lf 56628540203047) (lf 128106595147913) (lf 130857723322538) (lf 3408249))) (node (node (node (lf 1417373) (lf 15704580202) (lf 1417373) (lf 1417373)) (lf 1482899) (lf 5839151123) (lf 1657386792662171728)) (node (node (lf 118207768879251) (lf 16643981352) (lf 118207768879251) (lf 118207768879251)) (lf 8389107765) (lf 8389369941) (lf 3383707)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 112713432342723) (lf 1603340847750348836) (lf 3473749)) (node (lf 58827831877675) (lf 120410282221763) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 1187857) (lf 12215001142) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 1761367) (lf 16712016089)) (node (node (lf 972865490711117960) (lf 102266795671606) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523341883) (lf 1135028616763637916) (lf 3195157)) (node (node (lf 88521290514576) (lf 131956831289446) (lf 88521290514576) (lf 88521290514576)) (lf 47833655337027) (lf 131407277777063) (lf 3539297)) (node (lf 1417261) (lf 13758980293) (lf 139104396091597) (lf 12214255621)))) (node (node (node (node (lf 303109) (lf 16912449541) (lf 303109) (lf 303109)) (lf 4228259887) (lf 7449862223) (lf 61030076833839)) (node (node (lf 1220629) (lf 17046683665) (lf 1220629) (lf 1220629)) (lf 8120606761) (lf 136903762043033) (lf 17114718399)) (node (node (lf 2214830101) (lf 136351925076026) (lf 2214830101) (lf 2214830101)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3408183)) (node (lf 88255274378863047984037892) (lf 8486466154191170060422) (lf 1080992019110461640) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 40134926082057) (lf 40134926082057)) (lf 8781505959783715651750) (lf 7583965261) (lf 131407411994799)) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819325083) (lf 122060556427466) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13624713411) (lf 6778806339) (lf 3424585)) (node (lf 127005338427555) (lf 8560262142083443769540) (lf 1941613) (lf 3506553))) (node (node (node (lf 385055) (lf 16644104312) (lf 385055) (lf 385055)) (lf 1532067) (lf 1531274456545771540) (lf 1657386792527724592)) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810909) (lf 68725718556749) (lf 3195149)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 125907840311491) (lf 130307497435301) (lf 3424599)) (node (lf 10994736874783114616866) (lf 129207314768067) (lf 132507057873125) (lf 3539327))) (node (node (node (lf 663569) (lf 13422960712) (lf 663569) (lf 663569)) (lf 12282290327) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 32437673615379) (lf 119858981978166) (lf 32437673615379) (lf 32437673615379)) (lf 69823216705591) (lf 6376087631) (lf 3162395)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (lf 47834057990211) (lf 130857454854310) (lf 3457381)) (node (lf 4094042157) (lf 14832771277) (lf 9298240007368016167116) (lf 13422362629))))))
set_option maxRecDepth 524288 in
private def p2011105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c27984b709922c4c43b84fb11062c9443f8a01113219d43da86d70fa62bc444888a109f60194026825904b607bc2de86090d252806450865309f6021c040806700ca013c3f4849b1636223432886131402224459188890a76298c1b883c106ea15b4594c7870d9e1f643494a6380ca013400a85bd04b207ba500c6130a861a4c3e987d90dae1b3c3cd87871402165c2b7888910de17045318b2783961962500c087010228041e34b25961e1dac3b686d70d9a1f4c3a9877b164a2bc44484b25964622241a7845d0cde1a4c2a786090b7e16d2591c065009a179c2dd825904b607ba589c8a109f62c4a590c5890ca12c7e2df854e9407280c0304b139626226433a8b1d0f69290e5878a430ce92c4e589888d163621fc587876b163b1b5c3e98a7e9637021c0408b198722164424d83c69627184c34987d30fb21b5c367876b0f6a1e1c587887f0cea22645898b17893619e258ac1730a652c4e2cb888910de14ec588c1b30add2c3e2208530943706cc338856f14361ea2586c7d916171eec3c34b0981ba03d2583c04f009613e2571c06700c614ac027804b15c613e2582c2c9055d1b4e56886d30f491d6e1ba875a95d71d743e487a895c72bac5714b0388960df41a7847d13a21172580c6a90b392bfe0418081054e03d44354a4394861ee257ec29b10e52abe557886a95f7020c0408063105203dc0724af994ea1ed257bc0cb09012bd6124865895e7112c22e4af18c1a1a4a577c3750785298e29e85c10c1a298c2a84aed91322bae152886e95d30b1c3464ae78896117a572ca970aa12b8e353889895c307042c24a6582e6299256fca47154d2b7629e85508e530f8c26346d58daa1ca256dc61d0ad92b663068ad78a0e1a4a56ac2a310dd26864d0877c95a7110432b4ad18882197a567c37d0ae12b3630e856e95970d342a74ac989ae19f2563c5c70cfd2b160d98570958713642278451137d172629e85c906a2153a560c53d139f17042a7471380061c4c35fc7c30d7d1b063608349139d1bae3758060957f29841d34abd8c3a2a2a517c0a9145d2aee36e8048957300541f14ab793461ee255ac6cd0f8e1e62559c44b156302a422f4aaf855221ba556c34f0a9d269e3db86748dbf269c36f477f8efe153a35dc6bd0d752aae1be847c8f330b5c34046f18a9e1d5c22e462780c2189c37887690f312aa60eb81db096a12cc07e8103079a0f2c4df4aa785ee1a623a1c7c10e850bbe19f83f706e10bb6177805705d92a9604d80e29547100c1b54aa188060dc254fc959092e252254ec4c7097e124c04c84eb0229272e27589ca953712642474a998b1e15fa54bc9db0ce92a563ec8a93947619d23a0c7a30e8128465088674952316fc2b04a8f85fe2932546ca130f6d2a2e17c869495130d9c239475b8dae1d6c23e4a7394e60a5c3f74a878cfa2a1650787c49507127c33c4a738fe62a0c5394a6b8b2e16445354a8385161fba540c50714ff0be434b4a7d86fa141c53dca4d14f3281423e4a778f761d7a53ac7d50eb529ce12887f694e327f43bc4a6f8b1a164c535ca6b102129b60b680f494d717e44064a698a8629061be856c944b104452046f38042007451246cb80c21b2c3794a6785a20aba532c4410a6d298e52b869294c31e0c3ea873a94bf1d4c3e4876c94bb0cf41ce4a5b8c461a4a52cc5f300b9295e50787788bf3008400f8a0a8bef17dc2fc4a5593421d52529c61314a314ec2b64a4f8a76184c2b74a4d8a0e1a5a525c3910af929263498a47941e1daa522c23900e9290e367876e939b27343e94a4188261a4a51fc7c90ef517e62fc805c947b27f43b54a3b8d9e1ee237fc7c10dfd28e634b841f0d291c063e18700946f173c4fc4a3587be1312519c47d083a1a4a518c021003a28be2258460945b0b3c3404a2b8a2a28a61ee84c6944f17f402e4a2589ae1192511c7b714431f243e34a1f8d9a1f1c3404a1d892e19e250dc6cd0f09286628c8492942f0f7c26347598da61d623bfc4610eaf1dfc3d18756942b1cf4509c7c90ea5284634a87b5141f1f543e94a0d8a2e124a505c53b0aa51c563d987148e431b5c3904a09872227fa503c38308fa107c2b64a058ebe1eec3ec4a038dda1cde3d9873694030dd42b649ff892a123a4fec7d50f0527ee1a7855293f314ec2a849f78baa175c02449f5892e12324f9c21b03b927c62b28563080a17d402e49ef8aca158c202836a93c310bc4f049ed8c8e10bc03a49eb83da16f24f4c53d0b8216ba4f3c53d0b8e16b24f2c53d0b8e26c42d689e38f8a1e363ea878c93c308f403a49df857613024eec1e10589276e3bd87c90f6d276606880cf13551e263d1878893af0c3c29086a493ab044c26046d18da21dfa4e9c34f08b927464e6875a939f1afc00149cd8dae1d424dec1a70acd066e001819b1379272e274805c93930f6402e46eb8dd6271e02486c10dbd2716305856e8d771aec00149c387be16ea4e0c0ab137f000c4dec0490d761f0436e49bb8eb61b5c3da8674937317bc2f6805c936f0f744dac51b097d26ce17f869493630b5c33f49af8722122a4d6c3db068526ae0da81b71353000c03086bf0f861baa4d3c6c1134b1bac03049a38cfa268636787ca933f0cfc2da499d81ba123a4cdc0b908e526661478997854a230a4cac28f053623724c9c025012a04b408a806300b9) (ReplayFast.packedGroup 6 0x19c2377c7ab0ce11b9e3d386708dc71eb433841558e120552094c7070251024637a809080c31bbc03040498dce0122370c6e100911b26371804880071b2400146c78d8e000a362c6c500051b0e3618002954714ec5a349d9805e27624d5c03113552a863058a6893db00ec4f6419d803e06720cfc01f033d034e01780d2837700c40dd41b9806206e21c2c03307090e260198388870f00cc1c3435580420d521a9c02106a5010600d8040888701fc22140ad803a02b252ec597162d27ce01d8a5c889300a4551444780522a82222c0371549021e0438446873700ec1cd439f80760e7a1d0c03b07410e7601d839c86df00a41b74045806a0112127c087089109360438444817b009405e40c1804a030205fc025017d030e01280c2810b02141264179810a093a041c08302f1010e01a804283f307e44f949e180762782071c03701c5039601b80e4838b00e40e240e7806e039a1b5c02906d505de0418176839300e40e441c78072071a1b8c02906e10db6014836c86e700a41b941a9804e06a20d5c0270355069e01381a696f700945bd4b4987ee2d22177c02905dd0bc609e84f900b60bc25cdc3dd097d2e661ee85ba972f0e642c24b958f721a525c7c3dd0b692e361d2865693ef0f7431e85b48f470f7421947938f461e4a38ec7bb0e391e3e3e4878e8bcb17a42da83f70ac1178e2f185e500b91b7e30c861b13ee2e3436f8b8e8dd31ba403049f7971a2e444fb4b938806159a5c8c4dd05be1a025c7c67f0cfa0b7c16e84db00912e361828b8b8a1a1a5a4fbc6df13ed1b9602487690dc92e26287845308f92e1e337854e95272a4c3cf4b858b8619fa5c1c4cf12751f4e22087d315ad1e863d087a30ee12e06510875c8d7f1afc0014b7f899e209a397c7c30e5d2df62e0894096f7025409680c296f318241ba857c96ef1ee432c4b75899e19f25b9ca0515ed06d60da85470add2dc630e869296df170c4a04b6d8716122a5b5c5170d492d9e5b3856c8f07195c3bdc77b0f052da6229893a96cf19bc2414a598cb219fc3e0ca210f39180603086e90db117d62fa8a588bff17fc02d86008e671f043994b6585fe0aba5b1c05900ae180a18cc16502d227d218bc31900de0c5a57cc37d0cea2be424241218f961dbc26e81210d012cae3e989b28f0f2cac3c34b6189de13b402e4b5f80b2016c1754b5b81ba2d6c07a8b5d876e123a5adc13302ee05742464b598882182c2e1865696af0b3c48d49ef93de2d5601485648de3113437847a98f5219c2522c03914892d4e012802908e5274e22689d296a3125c2384b4f90be01d25a6c013002a098a5a5c53b0a7a25d2575c67115d62bda374c7c10dd12d2619f83e2968f15b4538854e968b19c4575847c9687009401484749683018406986ef0f2e1bf23abc45d0eae154a59fc2bf02292cf61a78b3b874e285422e4b398b8e19f24d1c2490cbd1df62a789a30ef91d563dd875508b92cce2e78b32966f295422e4b358f761d52599c34f166311744d1875480c7195c031879c965f1eec3be4b25964a1f6a39fc7bb0e7d04860908532965b150c30e8b1096571eec3ec8694964b1e242b64b238ede2bf258dc09d02292c4e305856c961314ec2e78aac960f182432b4aff88822bf60b9853895f70df4576c47d0ada2b8e3c4876095bb294c586869695ab173c446475f8ebe1f2a55bc5890afd1d7e3dd875f08f92abe3ed865d14c71e8c3d04a2386fa280622083a693c719d4546845c91430df4587806708f9227617b86949133170456e48958c260df4448ca790d251bb63768060911b2adc33a4889944619d2441c5870ac121fe523853290f714e43b9c7750ee5209e2e1867c8f8f004c08987288dbb19dc2b246cd93c616ba031c6cd00c512261ef89c30586131a031c7c70cf9012e0258877009b0944439829710dd012e026804b1132122444a806309f6132444e882710f61db436687c70db921ee04180810a6214cc220817310fe21ac25086d2904f0a1443947e782e62bdc033853281ab0b44340404b95fa012c2448895009a13ec2648a43054e21fc43584a3051e0a9c57f887710d6035405c8afa8dbb28b436e448989121aac57646d7858e1a02033ca750ed5018e025804d00ce018c27285248913012c03380630a55013e4fe87c480971224025804f09f6132436b47d38cae1ee63e9877b8faa1e6a36bc6d711391d4e32885b48daf21dc4508a7f0fa61b5c3e2868105ae0b3c43986dd84a621ea369c0b901ed1b3e54286928913012c02786b3009a125c2448ad510d517862998681092b28843b6448981060204584404f809a019c03184e50a51012e2f088950096013c28b84f709f613243538899148621fc557804d092a021c041808101ea03dc244846d07811af630585430ad9188636987728bc3012c02785170d5213da0a3c0dd153501960cc89f8809b013c0258ae3009a145c279404d960e220c27d804f0096228427984b7009a225403281470bc2198c2da414794021824356889900ef2a5434940659122228426488270fce01dc03286930d2e182411586210c3a223435688990cea1edc3dc86cd0d9e1d4c3bd876f0a66051c03086e90d7a1b7450085870b1e222443f853d0b920d3c4fd8aad08ca081408f80489403021c04286870cd901963e986d70f6a19d43568898809b22845718b07009e)) (q (ReplayFast.packedGroup 6 0x3256439800b001e00343d541c781ba0a0c12d825d038e21025c1c4d71705324e267850101aa2a1434b408f8292023c0834c91801a1dd2647c00d0f6532164848c85117532363e787730a6510ee26d843a991713ec28384991195322604f826a990f022422b8480886f10dc29b4c8589f6141c24c8954990703740794c8186ce11ba63fc457011e120263ec36108dd31ee3828106986b127c61a4c7988a2029422f4c778f121b8a519c5111465107620e847c944b142c5124c7591de184c4754c7391da18344774c718a8214fc35f4c6f8a0e3162636c44f08a21afa635c18b03dd31a6225895898cf0bd44864c65820e0aba631c25b04ba1ec224ec0dd093a0e442474a25944a14c2630c76d161d317e40785e70be2205c306881898bb25b4306896a98b707942db4c598896120262bc44b0ddd3156007800b0071314e2f5856698a300fc1d64c4f8ba210fc32b4c4d8332155a625c4291691312662282ae8e8f132c22687d90fae1f7459a86ef0e561dcc22e853f0a8214f425a84b30a620d44081840d0e8d311e314857c988b1c243ef4c43867a124a620c4d909aa271a0e3c48f091a0e5c1c9852900de071a3aac34f0ea930fe22784510d7530f626a843a9877110430686569873222c42886ea986f0e942984499893230d606e848c986706c40d789a8986310d4298443b887614c2617c5650ac2084c0d34c2d84921972615c97f088224ba614c5890b263064220897697ff112c3ec87dd166a29dc5ff86ee984f297c22e4c258ee614c2611c6131493292458746fd8d8a1bf2610c1c5002a06144f74c1f80ce2c3a60ec44b1129306e265845e95f7150c57d4c198b12165c4964c178a86187460ac7630fae1a4a609c42f0735304657b8906981f16242be4c0d926e302e1248ad098130d841a1430186060c043754c078a7a1d8a602c103137d300e22083aa980301fc03d8536910f221c007800b001a1d9a5ffc77308fa1ccc2984bfd86aa000c39847338672103c22f845d014a0e941f58732882b28c422584cb096610545f64bfb8e4a1e3455485ae97f31b0c3814bf78a7615045f7473386aa1cb439986bb0a8e0e1a5fac25b038d2fce5d18bf18ec61f5a5f6c5410a7e14ec019845d15ce0d3c0528bec97df00cc20a8bed870e000c39c4beb89aa0d4422e474787a21b0c3a34be991ce13f44724be7927613f449c4be58e0226925f1c2a5053623025f0cbe10a02141c4a54be192b213f44b34bdf83c616e25eec473067a123a4b1c4cf12c52f6e28f8521001d2f66211842d078d2f5e21f84390dd52f5648d82f5055d2f4e3d9828f0f850aa60658484852b0a5446182a9114d0a5614a829311452f4648285c712012f3e2678966979b17d402e83690acd2f2e0df85849793178c2da4bc780e610a45e2c5bd041a07ba5e1c58f0af92f06034806d0a492efe01d8037091d2ef645c88b516b222aa043c423010d2b362a18acc9777133c4af4ba7974e2ee617b8696975f2ebc5dbc9850b8e25ca5dacba3120e2bc44824bb38c1616b25d8c16302292ebe4c28ba512e52eb65a58bab8b8e153a5d4c2cf158d2e9e53f88f6974b14f42a7485f90be25fc2e3896c96ab009c5aa48578012012c42b4ba385fe1a5a5d0c441007e0eaa291c523086214a403781670ca215d42474b9f88621944293c06f0a55148e29380710a452e7603680690a552d1e33186650b692a960b380e6810309d412a81a8808b0204022499390ce230c14688a290cf0a8c431c28b114d217e2e185cf12d5216e08a84c490af0d841ef84750b6a083426285e91325214e45880cb11fd213e00a818f07c216f2425c82d09ee11ba416c473027611ba025c04b09c620b2424c4cf0ecd211619f835d10612106131803700720a0a41ec059022920e6013802504e920d601d80390b0920c62da820d0c0d1f860c387e0905b12dc273820d00b920a625088218b2219e21d9c4a30cf203745ad89ff01e60ecc239481d91f2096c12e87ac90170f7c1a147e989421f962cb8678841b16d410685bc8fc308240d340179032005a3eac8090fa91f2640287c88f871fe43e147bb90421eea3d9c81d0f651ec641287b08f5f205c3d747ad90021eb23d5c7f50f551ea63f687a88f4f204c3d34797901e1e5a3bac7f10ee91da63fe87688ecf202c3b340758fd201d23b2c7e90ec900d6011803480571f8c015472780321c9a022c0230089010e0118042808301e4016804080eb1f9403a400f801e01d2006c00d00e9002e0058074802f216c00b47d59092005a3e4c845002d1f0e41c80168f77218c00b47b390be005a3d8c867002d1ebe42b80168f5b210400b47ab906a005a3d4c82d002d1e9e42980168f2f213c00b47759062005a3b4c83d002d1d9e42580168ecb20a400b406b80d6005a034c069002d00ee01d8016807300e400b4035806a005a015c02b002d1c9e3f0801680db01b400b4037806e005a024c7270091000e39380028e231c9c38846f98e4e1be2363c7690d8d01863cb80608d931e5c36446c58f2e1b123a4c7970e911b0e3d986c28e1b1ecc38646db8f661b6a3a2c7c30e891c663e187188def1f0c37b46ef8f761bba3b1c7c90f511cae3e487668e471f2439146e78faa1b9a392c7d50ec9024639580908e131cac39241558eea0552094c77502511c1e3ba87628ce31ec433846f58f5e) (ReplayFast.packedGroup 6 0x2e342a741ff86fa0dd430984fb03fe01f4442879f165e28ec58488810cea225c1d2c497091507fe30985cf074a19640ff85f90ef21b4450787cd0d2a0c8433f43a58066184c29d85cf0f3e1e743cd8b2f1442283c4fc854f0bf219f433f869504060d34093821f138e336a0ffc0330c2614ec2e786570cb210f41d2854f0ef21b4450787cd0d2a19f433f821f19b6049c0ff89c6843f184c2e78227043e293c3bd865899bb057c0714cdb8836054c4d249c58a86271266cc00d001e00da4f9c48f085a27ca66bc42f13e5220e1b4888299ab01fc03c83ad10f9224622684b48c3318641bc889099a71f1439284b299a31c243e84ccf8eb21bd2666c44b1191332e1d8833d06d933265858a77164d22660cc8898998f1a4c578861312e932d65608c9994ae2bc25ebc6d10dc501f603f807d0cb9289e2fd8a2695d30d2c1d34a39806600bc241474f8a861d8a0e6c0490e9d033651c88f51182033464c8ae9039a13ec28388e50546229461a8873851623720e6c2f7059e230434b87d90fae2cbc5858a21145a19fc26484d7099e16fc47188e705462294252846f068a21cc50588eb0cf2164c0e688e8964f0df44e4c56d0cde11f2439c8a50992129423880b7016211bc43987f50c12282c475861d11da267c3d585b70b6a07944e44a0b8b1a19e20e6c53b141607342b74ae9819a2abe33d86b48fbf0b341d98abb09b6175433e43b389ba0b543404245848a197a090c76f024210ec55d42cd85a6083e2eb867e81d729dc59a8c5901d62b9a0d8ca4f0b9e2c9c4fc4155892a19f2066ca3911ea230415588f319321ab447782f70492033427d85010a0e239c472815511c211040d88aaf0d2906c635688ef1182239447a86090c1a23b465a83dd07be0a8c4528c35093e0c5c246809b01b61eac64a818f031a08fc2db820f02f1055624d848b06ea0e4447586130d2a1f645858a53054623a407fc14911490336460824905ee1a5c3eb87db0fba1f7c3918a630ee61b54066844115a219742df86090c1a23b42db81d101fe0ca415640ff8a6a0cb42648ae8819b0a2c46e82f704921a5c3ef86d5054622943ed8a630fae1c8c3ec8b0b165e1f7443888330fe62384410814911d623a430981af15ba14ec6278a4f15ea19740e681b10ba610e45058331019a238c07f816f065a0b3455d8c3f0ddd03fe21c81b117ae30cc16680fb055d03364708871106621cc3f9845907660d4c472872d0dd21aec0b780ff019a0552662c5d30cb106be2a381af0add329e65385b6993328e45f188f099270cfc1fb836c99171304644cc0308e92e4e2c986b49723323406a4a8989422a2251cc05f052e236a3f7c37d074d1b6e36d86e08e8f139423747158e8e0e9a386cb930e190fc621f83f10cad1c362b385630cc616544cf836a8dbf113422e46c986ee330224ec4e508e1052625387e480bf32640a4829700be232426b80d50f8a283c17b8697149a13ec24e405f852e052433d8c9905560bdc649805f11aa0bb436486970532228c64583188d9323343f8886f05a21f643eb871d14421c8c14c80d50cfe0abc15688a3099216fc07c81d1094a11c42378679013e02dc335826b0322085c0ddc05d033f0fdc262405f992620bc3f7886d00be1a5c5268a390d2a13ec28688cb0c36184c24b848b13ea1bb44688397018a1c5404d877502f6096c0dd88c304f61b7c510871e80bf23343f7886d05a21f643eb871d14421c8c06a8b910cfe0abc15681fd0992136c2df85c30b9e03e40e886e10d921b94469870d0e0a1c6c2db84c1098a10ac02f81070002022c0cf826a80bf050402f852b03be2d440bf8c88998711044634b258ac6159c2cb836a94b7188c1bd8b2514b5330622a847c997f133c65ec0d5092a14c2652c4cf01a929b603f8bd68e8f29d439d41c78b1219e20a4cc99052e23640e388c9029213ec283849d91960a644518c3506330a14461414985920bdc35688d5105e1fbc43686970fae1c8c39582ad03a20524466844d099612cc55483c911a616ec2f38747119d052617b86970532228c16487d70e460ab415787d9105e1fbc0a488cb093e0a144618c3501ba0c6428c804501e603d409981768633129c06e849d0fca123c46888cf06ea2b720a4ca77089611f463f8c590dde0ce40a481830d7e1bec14280d2838f326414b88d90556071c27d85010a0e233446584e5092e27d4260847102be026460180b70229071e14b8c9911b20bdc35688d50fe20aac34b87d90fae1f7453b87730532228c2528cbd119a0a144618cbf008a231c2208a6d119612640e380dd091e0c646524cbf894a21bc41087e50766234446788cb0a76114c3b14cbd8532228c25282c905ee1f5c39182af01f21394262847108de0a1419f80b11186096c3ba4cbb86ea32e6225847c949716445254821894e208265bc0dd093e03d265ac5b50d0e12fa4d7c49b135d29b622984810a6e03145364cb397621312658c04501ed32062508c809943328425f4caf8bbe1582656c29711ad32ae2b38ca98fc216ea653c7e10ac5328e04782ae89a313446514ca5885a14a2091c441161e048c29b4ca381fa12d21d4c03f075132860b184c4993f070c2c24c03825a025405e402d806600b4601883e993b162c5254c9b8bce1a32620cc411349326614b8be311ad325e0e885b683fb0b4c33f81fd0559))) (q (q (ReplayFast.packedGroup 6 0x1d944dc82e90bce020405a828d0f51144e28982fd0d351a16283853083370b5c342419786a20d240cd4193832e064c4df4a8d951a1182685c63f0fd934262ed82d90cfd341e3e589b09a0b0df422984fd08f9306e1ce8492815302a42268c1a9a07049c00b4cff88a633fa680c61d0d2933fe287848099fb05bc3754cfb85fa1baa67cc50f0d2d33de22984fd090133d626b8af299e7112c2414cf1897e33be21885b499db190428d86a499d7198c3524ce98c16339e12482d714b1339614787b29907032c62c4b8b89a61a0259fc1730f512bf622684d308bd29265078a809437092441cc4410cb9209626b8798902f19d43d946db8db60102409c23d0639203e306869482b3056407348098a761e9a21bc505086d20163e58798900318344f447fd838a16123fcc333079d1fd628e84be8fe31b9c3da46198c16150c50d430386062e2a1f6c3eb07da2bca288c2b903dd08a6288861880eb0b3c33f401989fa2c3a004c229040a1baa003c7c305ee09643b440058012001c00280190f6601d414787f88fdb07ac2db470b85361eaa2a6c4e508e9108e510867d14261d8c2a6845c855305a40b182c482ab03140b680ec803300643f84051987e1c2c0ce401980321fd4128828b0ff100a62c086350389009607b80f301b605da011c53f0a821aea00cc02900320a643f68023050a1fe2011c0250046320a014c6770032002400380050cf2127c013c2990f5100664048051005200940118009000e001400c84c902aa1eec154802708e61a2c40288390f562d4c3f6805581ee03cc0ac8176804f20243fe8825000a001c00481550f760aa400c84c900a2015459f880509e6112c35680170846204c57e8801161e1dbc53b847d06ea29240138817101d2bf615484c90012001c00288210f521a2c41c8b530f55108e0048007000a005c40282a911421eb425387a90846009c407853b15f9228622588a0967f129459f4a498552002400380050afa1ab43048a49002d338e5238b0e967f001400480070f522cfc1288c618f562d5614b877496a705cc5598b4394be14ca59fc28d0ff12bf62258009000e00143b186f50eba1d6457b8ab30f8609443fa442396aa203c29d844b00a200a40118009000e015400280170c262bb41ba83c3086a0934210853100e2108c3b784c7166a045455982530fe9205e2258009000e0014581834f102611742c68a1318c2005a013c8050896002402a80270a962c942cb8817100120661a781990ead1ff600280070012055436ec6a70f7513de2c8839a8553141c353882482ab0064264880900a200240038055000a19ec27c8b530942129440087a90dba203c0aa8507104a1aac00b85cf088219f43e7877315f9055640480190992014402a867b09ee13e45a984a10012001400384a50f5219dc40086dd101e05543d3837d05521f3c3b98b14855314ec3fe87f905521d843c4857103661fc23fec009000e001412887fc82ab203c40088090012001c0028155104a2cfc3048ad70fae1f7451087730cfa2c3c2e388190c521eba59fc0510012001c002857d073601c42168427098e045412982590f560a243fc415590020144004800502aa15f41cd80710a36109c3528b3f098d05560048007000a18ec318885f002e055458746dd8052009c36e401980ea00624e8c5cf002d01d60038005001209443d582970fe1014e1a88349137d00660028007001200643dd88090ff22d0c40284d70896014c02a89d10f961f343e28b3514c6283c22e8a810dde2094355801719c6203c303834f0a7614f43d688130f5e164431d857f0b6a16dc2be8233084e01d40f783e1061e14743524ce3805200240038055000a009c59285650b2e16fc4008ad118bf09243ba49d18012001c0028a2d0ed2094c3fec7990f551f8e37387c4882b112c57b89d1156100663fe86a7104a20240048007000a105400c87aa882b2d0c40287f90a0e0a343f68051004a008c0048007000a094c5d387d90fba29dc3b98c59018a03b40b684150a66132c3b340198d4e20944048b43100a1ff43fc828d0fda014401280230012001c00280190ece10540768aa501ce057c260441582ee055c5c684c08033141c22587e30032132c5408bff0fb21f5c59a8a770dde1cac20a847c8ffb1a9c4128009000e001412882590f56017c3fe48178012001c002880f18be16242f387a715f6205a670c54315d9337e21484c499b7058418a4bd784a61da25c6c15d02ed1ce62838ba68e6b176c16c86848e1f17ac2f4805c8a5b29841d5443d87020e0c4d4441b85ce0ba402e4221821a13120c0c22103020772190c53d0c1a153c16ecaf5043f28fc3ce4203954e1ee457a41ff97ae153a0d8c5410ddd066e0ca819a82a70b742ed867e824f173c29d8613024e1a540a9856d0f0a2c2c510879f0cfe0c8432c41538c26049c349853b0b9e00cc0ff841b02a61e7c3ce8b2f161628844fc854f0bf2293c33e833103621cd41c284790ddd06c61f7817d0e5e1afc1a984510ddd054e30981270d26106c0ff80330d2a087c0a9853b0b9e01f432b86cb0e7206c42a786d10f9a14b433e41b188360cc42838384824f184c29d85cf0fb21f5c3ed8b2f1616288453189f90a9e17e452781b10cfa19fc03e820302fa0fbc09386e50e1e26c40ce41ff8c2614ec2e781ff0d261f643ed8b2f14c6) (ReplayFast.packedGroup 6 0x5cc43f4d3189ae209a697c113098934b65ac84d70f3a28844134d2b88820d3c32b821f0a9d34a626b8d27869e1df2691c773161d34862298bf119f1347e0c681c485b3269416c89c69a3b0e6c2be4d1b868a1582672c0f701ea024c0734cdf868a2a4433e4cd9817211c2660c5e906be16d4217834299030b3c47b4c718b8216b262fc8f712462cb448d4c5583da16ea603c25f04c21f0a4e4c9fd14ea27225ebc10d027d2ab62e08aac979b125c2374bc98e5612cc44886970832052c045822b134a31c43b14acb8bb22b2a5e0c877001a002c00787c2977f059c07147958afe15f41c681c10075177602487950bb92e7666f84c096c302ac5838a5f15cd1d261e887490e0921ae435800d001e002c3d44b3f887e13543424b0782e213642994afb827202f251ec60b11d921ce43988c0944f0eec22449ff848e1baa20dc33119810016002841a93e3001466c49cb800a289a387c0050e1d26fe0028c54937b00145e6406b800a01aa4dcc005173921060028bc8809700140254069800a01a201bc005006d20d6002884080db00140364039800a00e23b2c005177d00ee002803a8ccf001441a45f7800a2d822fac0050be9178e00285e28bdb00144e544f3800a27c2235c00513790176002805c88d300144dc44018e5a0d520ddc13d02620b12003c00508d61e5c01d85ed0cce06ec25087b3000e16fc01a86750f6e28fc23483c3080213ca0ddc005007200ec2f685810f4e199c23587970f5a06ec3d984ef094a1ab435387d50f52005c3d8837d088205cc2838a53147a14da0ddc0050376001c23589ff08ea00e401d85ed0b021e9c3cb85bf0cea1edc51f85f701761eac03287748bef001401c803b0bda16043d386750f7a298c3d680070b7e1d942fb89b9002e26fc3d745ed8cce19dc2f649ff880a0db22f6c0050f6611ac00385bf007200dc01d86650cea005c3de8a630bda1f544ff87ad0b36110458385848bdb001433387b308d61e5c00386650bda11dc5ce869d106a166c2518d1c8ccf001423587970376001c2df876508e211bc1a286670bee26e400b87af15f61ecc54b8ac095f700145df87d500d200dc01a86a702ee1ec43ba80f51a1a141c1018bd70179199e0dd8471016e17ee3d485f185461dd2279c005000e01b4333824c88d700140dd8007007200ec03685f10bce17ec00b87af07c613cc3d984ef19021f543d6846b08de2f042ac84bf0b021d9c3d3845309fa182c57d446b800a06ec27987b319021eb427787d5000e179c3d785f1002e1d945138039007611042358475068a15642c087a71627150c1be8abf162511ae23580bb0e1719dc61744f3800a01b400385e70bf60f8c3b28a27037600dc01d870b178213cc4ff8367167e11d25e0c00500da001c2f385fb07c61d9451381bb177e11c459fc12d098a2f02279c0050f5a06ec00385f1002e179c3d785bf007200ec33a87bd14c613cc23a85590b021e9c4dfc60b15a513ce00280070be2005c33a87bf0ee619cc3b28a27016e13cc256470b800a06ec00385fb0be2005c03685e707c61ebc3b28a27007200dc01d8493097e1f543b384530e161eb433a87bd0f122a843d385810ab22cfa385c005007600d40368367049a0f0c33a858b0f6e1d3c3d345ed800a00dc01d84930faa06ec00385bf00da1d942a585ed08a61d9c26084bf07f60f8c4dc812d08ea11c41b68a9708d117b6002854b0376001c3b2870b0cea1edc4df89b90bda0db459fc47508de001401b803b092619cc05b84ac9537143c34949bf980e1eba385c70b0f5e202629e87f18fe219d2385c0050376001c3b289bf13721eac4048471016e1c2a404c007137e1eac251870b85421ea2234c005007200ec1a283bb0a9e160440441bb8d0e001e00280370076339400b8007099206ec3d986750f7e1dcc23487d5092627fc27d8b0f0f5911a600281bb0f66339400b80070cea1efc3b9806d09da09342728767099200dc01d803509fa2c3c29987ad02da11a459f8699894603ba0ddc4ef03761f52277c0051a3d06ee002800709de01a4276817700da339412684e5006e00ec01a81bb0f5a11a4250877501de343a0ddc005000e13943b384fd08a613246728017007200ec2208b0f0ede1dc453b8a6315561e9c2c2860918be1972003c00519ca005c01b803b0d1a06ec3b3870b0d4e1ec46908d0d000e124c28086990faa1f643ee845314ee1dcc68d87ad153611f268dc0050f621d94250847108de04e4137836300ba1eac171805f0ed12a6e0028039006e00ec01a837d08821e9c29b858102da05cc33b80f50f511c2e00287b319ca005c34686750f6e1d9451f8d2308ea0d14035851100da06ec65985bb0f5e2b043cb8a9b0e1532ce1fb83e08a23082c28841bb800a01a43468d1b19ca1d9469086a70f66348c23a81bb1a4a106c17483f7196506ee00282e305760b940dd4d258e161eca691c26f0e153486002806900da1adc2958d1f892e2efa68ec2a70f51346e26089df1a3304bc08a4d17952a1a5a003c2f9000d339667287ab0d5a0a6c3d94ce584a21f0c3568ce49a2b07d410b4a9b800a1a3420d826f06d211d2279c005006e00ec2498a9b13fe13ec3d48a650f5911a609d84f308da11a41e04d13841207ba686c0051a19344631d85849a1f0a8c3d44d0d8c12184c41a87a6937f001412887c30bde)) (q (ReplayFast.packedGroup 6 0x387c2c241c184ba07043528e0304b6387c24941c186220c4c34f81c1172e35ac036839305021612712c2d11ac6388e66882ae97b711cc41680bc8727003c1c98bda9c430c4c06c82829c3f0e5c01d4e0381c2380a70ecd6f0b01386e39b86e09c330e5c2c24e178016003c3d84e15886205a411e800c9c27037c2494e118c7e18f44f84e0f8c6618d44f84e0d87be3712705c2cf0b8638261248a58972f0e5c1cc800b007507060e0800d0c8a2e5a703c00f001600343ea4e0594422dd2701c6450c8e27c2700c04501e92f6e5ed84929bff03b409581769bfb0c2c3524dfb84ae09543d84b4588962d12574c3ed15d137e63358665042d37de26084bf021a0f6402e4c2789960d3c6138d9a9beb0c446df4b298c3a2ca45664c138afe304c2c041f983f21f120f4c1e9001937ce02f88e49be3232c15188ae9bdf16142bf858b073537b63468deb85ca37a6171805c9bcf173c5ba4de58a7a2b1c2e386cc809b0b046e14005809a00124e5c04d13951c3e026870e937b01344de4841809a2102006c04d0019002e026800a801f01340074bdb809a2f6a5adc04d16b517de02685f68beb01342fa45e3809a178a2f6c04d0bd927b602689ec89e701342794043809a010a4f0c04d13c10176026805c88d301342344583809a26fc005800f001a00ec2c1465b8486089432d4de3809a139c271805c9bc302e46efc13708e134ee29e8d3a991f01340078c8e969f013428d851d169d33062e38cc09bbb0be44c54215842a084c13a4c8d82de14246464ddb809a16441e183bf094e010a6ecc04d08d216da648c04d001e32426ebc4c7141a12fc6eac1311b0d374e33a89089ba3024c0714dcf8b0215f46e6c23b03891c5638a84829b97184c6aa8a4e9b93138c2624dc785f21a6a6e2c5bb0b6a08dc0f74cc5848e33126e1c23503dd2b8e3c487db0c262b5a4e3c507112903ee1be8aa115c61212051c42706820f82048c9c70d7e028c07d80909b83098412f87aa9b7f191c3524d8782be361a6dec5c311d936ee0b48db69b73161c2bf4db782c213026dac61d11d929ee2258a7a9b670b3c5c54db186260c4464a4daf8a8616b20e6c7cb166a2bca092c4d70a0e2c0c22587d90fae1f7459a8a7714421dcc5798ae708fa19f4340868506a204941c185db039936b62d984c69b57043c12d80688d9f1b3c33e4c6d819a237a58ecb1d0cf92e1e28e8c9485ab2c3c5c3876c8437126c68941fb913a2a1403a41f9941e2272094c4d716721f343c989e913ce1f143928a630f962cbc3e785c70a7a1df42e485510cae19641a4817f03f610e410d8a6d134a1c643a28c6d0d7e07e41e781030146134416a852f02512a8e30e8aa29b5301d46d3ca851771369630e87868c4f283c39286970d2612cc11584190c4d368e5dc88de975714f45d54da186fa2a8a6cfc6ab11dd36761fc83e29b3713f42984d998896365e3f1867c9b2b231414388f69b27245c0cc88c49b230a1414b88c29b1f059418a4d8d898e12fc09881149b17015c27c4d89923a173c48b4d87813204526c2c8dd1b070a344524d819b02173c3cc88e89b031e644774a01869e28026bfc8ef11c623ac58488e093e3013400589f09afb2fb44754a3d91de28f447549c1889e06544e0442187ea131c25f813107fe13e21fac42107ea09326bdc2ef098e12fc6bcc131080613e263bcc770d792d0e0b98b43156135de225837d069e110438a8aaa9aeb0134006800f00161eea6b9c299117935c614b88ca9adf08ec4df4d4d853222ba4dfc04d137d349e5c1867c97db0a6445a47338cde1cca5d6c44b17d90c862e0832080bf099402f464b8b4e2eb2324c04d025a017227ac64900e6192a278c4f100b213d2660c53b1a4d31c634780cc8327007c0c94197803e065a21ec033087930e613280cc8e1b177c386405f8d1e017a619c03118650f4e1e98cc097ef204461c48838a7a31c22f9c5f311052fbe19b8bee86770cec5fb4bc788622f1a56dc54315b52ab629e8aac98d708cc6354d13884e3532288c18f0a21061e0c38d1299bb026466e4d6d809a0034005800f0f4d35ae026800b001e00343334a45809a29124dfc00d137d35a64a3899118de255a4e4c50706fa0e9c4e4873a9acf291c342430187660c02549ca930cad1e0e220860b0f062a826b2c9c90f3630b2620c61718812c7658e87c49ac70b4433f4d298a7634a26b0c44b166521be53189a2809b013443742e185c21a32300c60100812e1e5098a3f170e11726afc34f09ae1df26aec54102fa15426adc0150735356614b8c948e271c4c0dc4ae58a7a2b9254cc6311531089e34a82271aa5355e00980bc9aab2c3434d4d538a7615ba43bc5010d2506a60c281a890df21dc145886e9aa3174c55d478785f214ec0d987870add2e563068b9515e9353e2808a7e9a9b0d041ce4d4b89ae28b2422c36110892d9e1be8b669a9319442db4d478896278a16dc2db09c3138434044df89be0d2c22e49ff848627fa5fac5d7048e196220fcbf50505107620f841c946729d45078a329a8b1f643eb8b351442337c22e4d43868a2a426a0ca5515f91b7e26986de8823104420f86569a7f0f7c25f4ae58b822b9232ac655065934f633a89db0aa534ee2e38550839b0734221477d8b9e1df269cc4d71663170c5984d3789a619f269ac507165134ce14c8c9490ff) (q (ReplayFast.packedGroup 6 0x1aca1d4c37d07513cd64c78981126625544bc8d0106fa2c3456d4f339236170c48e4f278d423c9a07dc941127223ec492893f115a03ec4a14ecd80e22d247664f319d7a3cb4797805f1222246c48789191a5a2472797c8ef11d623844768d2d11c53cb606689229e572d24794c07306293c9e42d84c1097e02747904f2389f63c8a784cf091e4b0afc71a4f23868a3a0a790cb49067e01b2784cdbb1e121a3471a8f1f825e2c6a73bc9911cee262a6c9cd9311bd3c76495896b187625b278dcf19098536d66da88ea9e333b0c2384f178a2a3c56007800b0ec93a0e74086970fb22cbc51d8e829e1b0ec47894f09907a36ec784831b1e1a01cc29586b316a23b0c71a4f0d80e62d2478684c29e270cf41cd4f0d907a01bc76184711e123c32788c9831e1f18744bd4f0d8cee1aca784c6a11e113b9642f897f123a25b47728d3a9e17230415188a49e1320f471a81611d8612fc1fb833f1d760db2783c6a10d6d3c160d582169e071d944dc49db93b6192a777c1b3138920f641e82ef057e131276ac285121120f61778ecd1dde0c6c1778ecd136a3b54007800b107a0dc2780c0cd12213bf64b98949130a24dc4c8898b0a7a357a77ccd190d193bbe03782ef098a3be425f86a11dde0eec0398ee10a56123c6c3812f0d193be617784c5097e3be477e4ec3812a3b0a77fc99512dd3bf617784bf0d421ad277dc54f03fe1b447718e9a9a7325144c68955089634e277cc06f1dde166435086b281cb02640728ec301ed273e4b88983139e262277bc85f0cfd3bd64b98949126e26444be8bb71a512ebe5d789909de723cc778c29711b13bbe1b78373002620f2776c3b907fa0dca775cd3d1db53b861d8833d06dd216e12f885a9daf0b5c4744ead850a243242dcead10b636ec0068235047a16dc7708b49097e19dc76b4ce799ce231252cc8f7120a230c1678a589dd3241c14488b89daf096c12a86a11dad03ee06580fa9dc300447704ee7919e0a8c4594ee58da23b8e3e680749dc311c47618e349dbb217c76e897090b7097c42d4edf89f62d2c7688edb0d2e1f64597854f10be3b764c185c113113b6e467896912d624046808ed9961a2cb2190c32112ed3b4646d899112fa26144c5890d175e06cc3bc89fd138938564a088fb127a250c49f88c90c1a1e1a42dcead1da20ef41dd834510b6162c2cb85951c2a2d24722800d02d239146db800c9d9f1a5c34a8e690c2639b2150c91f054222a2722c23d046a16da70acecf097e38542da825504b6131407c812f02561a347228ed79cf22654638891e9c8b05a4179851719ca3a7c4398e451c823a6c3918a6690b700541b882ef1d9a016442d4ed58d42130a769c8c30546229a768c01506d601641fb8ecf90b63b360b481610985216e008885a9d970c4c188800c9d9301cc18d4ec79d7a3b160668923122e2464093891c9d8704b408a4ec18b26033448789231226246448d8e5f12393afe47588e511ea23bc5718eb29d7b03344904acf92b225f456789369d770eec2384eb992e226245608982962711045894eb795423ad63bd8b589d6723ac47288ed15422382758c18d0b093ab612f807300e23ab2757c8d1052e23aa52cc2490c16170c52c4a8d951a19d2756c25b06293aae07980f50266030a754c8ed052e234a753c5430add3a964778ea3853222e274ec9430896254a722cd391c8a19d43db8a130ec63a747248ea19282150c49f4e9f931a2364149890a9c93135c7244e9d928623bc51788b89d37244c22589109d330eec74bc3b109153a562a7867d1d27135c49e4e9191b62434747c291117d3a365978b0b1d123a2e5a58e869d1325ac4a6896912560df456d4e878aa6192c742c8ed0332234a741c675130225bc5d5898c9d03263c4c8867513b62eba73fc69512d618744b44e7d9a7a25c273dcd3d12e539e64c788db053e23d2730c9351cc22622663cb4b10be2a8c73b8cc70fb22cbc585854f12d625344b48aa1125539de49b898512fa2ebc10f8b589547217c4c5897712fe25b44a98e5b154539d646c890b050e23ca739c9910a0e255a738ce6d024e39be283894c9cdb141c4a74e6b91b623d4143890c9cd3262c28389529ccf021410b4e6586fa2542731c8d1054622d2730c99112ae260c4bd8e5f95c62a82670c98b12ee25fc72d861d19c12ca64c58977165225fa72ecbbd116d396e4bb837d12610c86190897496972d2c4b5854312d139664c88983165225ea72bce5712b134e669c89869caf33d44a44d39930234e44a24e539316254c2838e529cab141c4aa4e53931625fc4b6853d0d2e295c2a74e518ef21b4450787bd0cea2604407898e9c9f0a644594e4d8a7a34f2725c9891322260c65a89709c93278c59889809c8f25344a98ac112a1391649c89531a722542721c8f9120e24145ac89029c831edc33a8909051222ea71fc2531805340e6818796908301741ec88409c7b057c04c80e69c77170471cc53d03fd385e0068e1698ef150c63b4e3793f6270663c84651382117271acb9d16921312719c62d0c5e27c2718caf308ba11344a54e2f8c761a92716c25504ae00ea715c09f01ed350e53187410cae350c1d34c05891612341cc80db13e11b6e0b881730db503f607e8c049c5308e40e24e2785de0f0a5cbc34f166d0e4e44c85c105b90a06290851f0d3a35ac12e81c304b6) (ReplayFast.packedGroup 6 0xc7a6dbc59309f613241798db7062e127c1288f8f9e5a1a5c3ee87731f1d3e464928b0f12853e3e7528f89819a2c3c4874e7f9f020a840b48e7f056e3c1c1508169033e157428a800f046a08bc7c485ed0d16085a7c5cf8b131e24cc4c38f8d99c61a5a7c5c6750f6a283c34b89371486262a7c4cf810d653e1e0b48515148a003c11e85849f0b249c4a8894f1a5a254a783c2a102d2067c15b8f0706ce119c7c08f850b123e1c18fc52b1d82094418f4f878a2a0e746db4f859f02067c7b48f069f031a841504f339f023ccc33e4f078542067c15b855d0806112459285951e0d3e0e12a82570ec93d764a38af312ad0a860cf8f5d05413e0606a8f7f91de209c4764f7b928a26044aa897908962bcc2a18cce9b87251c6a389568543067c15084e51b863dec35a431f80e20c7a7bdcdc3033e0a8415b85931ed13ace75988ee9ea3260c49a895712f62a844c44dc3833e0adc1508dc30aba378c27284e71dc20c540398235045e2d2410b84c705da095c08a42a1856e15740cf84030892289c59283bd0b2a0a8435b4f2b819a3c964888e9b13c50a862018b251e5617b42758dc31e4a3b841798177062a01cc11a822f1692085c26382c7000a03e46c3887301de0a8415787231c81370e1888dc29e9f0a9c4564f2b88062c9435c4f259dc23b0c79584c69d971a7c2194dc39eb63d42590c431001d0ade6e1819f056e12dc7928f4e856f067c15b8b2109ca3b2c7bd86b49ee3096c7b84b9983ca2e640064f7b89ca16643594f7184ba01a2765c19f1b860adc59083590772100c66583451ee2378c2728ecb0d3e378c27284c905e6316c7bd806904ae16dc7bec1d11eca21cc6ca8cd185a2035466882ac9ef7391418a4f7989ca1ae27accf591eae26327accf5911520a9c48f4f59859e1a047ac8a211c8223c2765c4c906260c4435c85911ef619047658f789ef71e8c62d8f799aea002c6b680170f2e3dde29d877c9ee3067c6e182b707720ef41dd8403199618ac4cf837108da1e8c3558f711c8a0c546c7815b1eeb03bc4c94f73945a245a7b8c31306223dbe0058f6b991e0a9464842b788060dcc649836d09ce131c00982b69d9b3b74725867d0f961f145978a0f0d2e2eba707cccb091e383c2c24dc39ed6067c6e18ecd09ca13241a286b50b1a0bcc18b82511edb033448d89171242171c42d4f6b9d9a067c6e18f6989ca1aca7b3c5990d690c7e039831e9d9b1a847664f6592160a2c46c4f639dba19f43e58b2f0a9e3d86480828b119d3d7e6ba8b4f152f003c006800b0f5e1e5c2e38a9717493b360cf8ecd1ebb004c19f8a949d9b3b840cf8ecd1ea20c547adc25b04ba01b24d3cec9134e20f676e883c9eb319d43db8a210d023d5e15388bc9ea33b845a4800b15293b8603881611692131a766c19f1b86139c039806f16922c6c2634ec992de26343be89869b87067c20182ef1dc2111c1b9801307760b946e184c69cff3b242954dc38d4205a418d816900e614ac6dbc31704fa123a697c00504c5345e49e8d0f9a8e25ba5cdc7810da21d643de8675128a2bcc4aa432191a20c844b44b2185de111c0098a9585ca131a42dcb4b10b528464a389571a8e263242dc67d0f961f145978a0f175e153c73f483d947e288433e89ce85cb04c415bc1610229067e179885b1d9a2e6c0cf8e45056e0d846dd883d142234bc0368dc30b26162432882e4907b20f4508c2bf09810ade766819f1c8a2e6c42d82f3056e28440b48d2f1642165c1ad8a94964328440b48b9b1d9a067c72282b710b60bcc79b8f510862003c5908dc294230adc766819f1c8a15745cd885b05e634fc4ea84bf1b6e01b43d883d91e6e2c942c58595191e35b400b861314210ade5cd8ecd056e20f635182e5857a16da15bcb9b061e0c2c766819f1c8a157442d8d3f13aa12fc03687c307b22c941478c8e833f2e6c41e868d05c60b9415b819f00b920f67ac883d1b762e6c6878f571a5e3b3442d82f31eb60d643cb806d0f621eec68b85990b22005c0938d6c9a2f1ec403684fb1a2d3d6e64984c5058216ea7acc6a11a1d3d5e7228ecc9eab241c14288ee9dab3b544784d0f9b762e6c766885b1a7e27546fb84bf03ce324c68785b70f6201ac03682f30c123d4c5088c8e9a1f216c7668b9b13aa34fc6dd803b006e0eec2488df700ae00d4185877502ee33946874f538b3216443284f518b720b042624b9b9b763b347228b9b0635370e0058a94973736ec766885b0d4239142608b9b022a015c6e185b70d3e0c6a590c59316413d3e0b48f4e97372e6c0054f4f8d420c6a68bcd17191d3aee25f84c119263b0c75d4f25847a16d2766cf251d992a563d884fb15293d3612c831c9e971f0c3d887af002e1dd43d38eef161a340254ac697152a1eca697c00b085234ba7a4c9d51e4212fa1d4c92f11a625d44a883a9116d3d1e7a086970fb21f5c5858a211e863d164c1890b12f62cb446c4f438d02135c4a08b8512853d064c28991129224dc4c58d2d12f93cfe249848b093e337279ec2751d86131262fc91918be231279dc64f1ad531ce63988f49e6f0fdc19f836a9e4f2464309891c9e13333c5794ecd9d9a3c9c18b831b00e62d24784868d098a04bc12e81149e133c9c7848b931e6d37ce6f98912890f254c72d84869e73261449b898b12b225f41be844b0a86182c5764f379e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3eac1b882ef098a016404e8bb09f5738d424e816382c63b0a7d4c307063a3e4c649836d098a01643468bb104ae2d7a52bc91f12de26044c689090b8e2e8c52b8ba49f4b097412d87649f3f3e7c49082ff12153e7e7ce82ff1f3d056607b825702b203ca5d7c973130a26445d789a116713e86490897b1306242c30e89b29f3f3e7c48b4f9d9f3a24027cfcbab12353e764828bd117493e4e25f8e7b05dd3e2e0e481f3047d3d7e46b8f4b852e23c26c9c9171236364c29e85529e330bdc48b4f1785ee246277fcc9306da100c25f4ee385ee248254bc2f712350c1e18386b29477066447943078d520c1a18ec4e5088d0c1e18e83bb152e067c18348178a3614747af47f580160452183c30719d6147474f83450fea3b8c26482a10f962cbc51d88171d163bfa40bc25704aa205a771cf191c6939ee25f8ebb00e22d2254bc6a9068a3d6c12d825d0f6601ac0348a970f751fd6223837105de1fd46e4c4c51643016458d485b92de24f44a68e931a8d1a662e3864b063f1b443de8ee30cea247a18ecc9306da0dbc02c84031b921fd458d43078b1e18c4649836d06de1a9402c8dc90a3a2c6a150cf730d022ce45ab422f9ae623ca0cfc19f08060a8418f8307067e2c8455a86990aba0d6c1b085930b12096473d885b045e0c72770cecd0d2a2c347704ecd9d9a184c30689749dc31a543ed8a630cba25dc498895314d225fa766c9770c3a25fa15aceb3009e3dfa117c22f0569216e26482f30bda017408684c704a63d0427d86970fb21f5c5858a211f263d1234cc2a1060e2c8455a833f033e1a64272885b1cf61ad2729c4fb098d216e150831f060e067c34c82591bc62c8455a86ab063a08bc729469985420c1c5908ab5067e0c7c0cf8403068a0dcc2cc85911cf61a6426482f304b23b347688edd1696216c41e87851e893b3612c82e3063a18dc766469985e617b402e810d098e096476f4307863e0a840cf84030b360c1c34c855d0b122c946f18f9d1f2d1a66183819f08060c7c2cd82a119960dc41b684e708da378c1de83b90b223e5c186830f0f4605dc00589f119221a64151886a860f067c201831f0b360a84183855d164a378c7ce82f30b120964130825f1e953b2e1d28ee1091d0c1e0cf8403063e166c51382a109920d14665837106da13946f1859104a63b2c5a58edd05e620f43eb8f8b060e3c5c767885b13213e2e42d8e749d970c340428e53856a18de1298f9e8b37164c2cc836c863f0a840cf8403063e0cfc19e8b21156a166c2ae835b0c6e17b41718ecd001e394c12786b71f4a3b2a729c31f05422c8455a859b0aba067c31b85ed05c63b343548f4c8c6f0c7c2cd836106b60a845908ab5067e067c20186371ca53b3611a822f042d39ee7d28fa09ca7132417984f9021a131c27d8fa51f153946263813109f1166e150831f16422ad419e833f033e100c26482f3068a39ec7d6846709ca0d6476e824f0b363ea47d58ecd1d02394c72885071c8d2c8619f85bb1c8a267c16084c702d22c827d6ceed1cf60c7c19e833f05422ad435b830d001e146c7654d179736345c49e89431582250268bcb9b1c8e345c6a389811582261a7d5cf8709153ea6186800f0a3619142194ec992de260429e8ec89a1f24f4687894c9f4f153c3688a3f0f9a1e7432c8989167225fa7d2c30d0a36003a7d0c2bf098d39ee0cf8e7b09ca18de150831f067e0cf435986690c6d39ee18f833f0542067c7d085ed1cf63bae0f385ba9cf73e84150819f0bda100c1b9858f1dda0c7c19e833f068a2ad417186371e9a0bcc11a822f060e085c0c88e7b12de263c4c088d712f236944844e7b96963bac73d4fa38866003a7d0c2a1063e0cfc19e8eed0d6618de186830f001e146c31b84329dc314544f84ab582d23b8218fc19f156a3da418f4f9f84be06aa78bc30909161454720c00d1e2d2ad6150830b033e289c18f830f1f3e0d9c02284e702ee11b412980f709ca13247d088f1131a2ad47204fa185420c2c4ca4f9f833e0c7c15084e7061e05dc2368a2708060db41de8f9e8f47146c32087a29f3f0c2c7cd4f9d861a021415a4f9b81ee264a7ccc51709150c7e0cf84470892165418f86b69f2f39140f385b70b760f743284f95920a170c4834f938f323dfa18fc19f088e11242ca83bd0aba289c15082b7063d3e064c088d712f2261c4788bc78b8633a215ac2bd056a085a18fc30d010a0c3c1858403063e17b417182bd042d0c7e27c8993026e339215bc517063d0a860cf82a11c8a2f1c15b4f7d91ee237c14488a8978f005454a8bc702d2003a6f9cdf312b13dae25b85b508621942513c467144d0ade15b82a1062e39147b8831a97332b5c48946a38b2a1ada15bc2a1056e39142ae819f080613243518a951732164c59284e51bc63d6474b82f305da02147be82169eb30944783c25b1cff097463046a3896e1a8c2da4c8f923e03544784b99833e0a8454a82b71cfe0d9c273846d08ce13946f18f0717320a84722819f099201147ac8d8f01e52e66722831302ee2e647ad825d191e00d407b82a710d53c1e0cf82a1152a0a841288e451d2f36dc18a4e7f8542067c2248a27077a391473f83151b1e056c07a89929cff0c4c7ad825d1ed536de12a825700d12a5600983df15290c7e2248a271d2d0a8615b819f05423c1c19e835b1f0239fc6db858902d2) (ReplayFast.packedGroup 6 0x440c781e5042e2964042806f0462039c0bb86a501de13ec144cb0f051222aa729c27704b609747b8881d0f562c6c2208e53197916ce25b86a51f76190c2d98e6698c307a422390170cee31842385023918a408614b88dea03f235480ec29711dd3186630901b9b2221ca80cc8cb051623f2630c09704b6318280bc25104ae09543ba828b0f85111e805844706e20bbc8045013a02624f44a3893f1eee250a809d01312e225ec46c895711e614ec0cc901588961d5a809cfb90f962cd4579894d129e3ddc4a950119192403e14b88e2939f2d2c76e82b7190a135c46c8983139e09243058a3f201b1e7432c500b83d2165c2248f370aba2c94804c05904153f7e48789211232244448e8fdf1225401e15b893e9e973e4c4ab4c8589ae262215bc4d712f5082e2628ca1163507a60f4820b056e15741a28c851d3f235c145890904a23d2a642c5ed09ca132433a8be305ce094413a809f0f6e284c23286d791920a2c47d42b783d20adc2c386b8856f0adc10584c903d2157474f8595089211b436b891f11ae263c4c68da705160a8c6424da79b4e28b236bc4c90cea1edc51086d71fa30a9446c41f983f228b274fc2b70d610d9e309889c856f067c10581e9056e0d9c74f85a311ae3f446758b4f04b63f9e12e806a9d3f082c0f482b708da13242ae8fe71d3e401612d825d0f753f9e33a87b714421b5e36b82751f731a04167879911bd3c7e7cc8b6b085e0e72511c97b12ae26245118934991f0b3c16b88de937b14447a842b7880613242ae834509f20adc4de898d128a25545798b350f96323c12a82570f6526f609e813b09923c9433a8dc30f6e284c51080d504ea3722288c6810cfa2d5c2e18a2d1239082e0f4851104161a8e2c386b6841714441058fe70d1a0b1c351891f130225e44c7861d1c6a03e44de46a38a2207a47f3868d0d460da40028be2937b0bdc624889c8d471a8c79b84c519423c7a105c20b03d2161c28886b6841707a42888fe70d1a1a8c163855d0b46198c5a385b707ee3cdc0e8820b000a26f409784c109f62f8c48f898f05ee3ee45dc5003853222a27d0cf45161a3e8203bc0772003240c14988d080ef3ffc30e80769fff234c14989049ffb234c15188b69ff73cd44c74ff985ee243a7fbc98312a233d44a04ff58d2e3fc67f88a969fe726fc4f882829fe3187478b4fe9885a0e725dacbb51fd2246a7f7c91d00be23ba7f6c91b00be23b26decdbd11dd319e63389229e6b247c17b8f349fd7248426b891098d331a44a44fcb9f961a4a7f4caf112393f9e28886b2973322745cc4fe582562c6a678c3dd19e133be1ee8cee9a4b141c489462b84b609743b4805f0f551446315868d0a22349478f89b69ccb25d44978c2b1cca0e9a4dbc4c1098a146c5a445118c561a344db8fe50a3a1a747db85b50b6e0fdc288800500d6097473d4fe39fc623927f2c9b70c561a3426084bf025e0fdc02e800503c61fd47b88e7a9fc7238451188ea9fc3253c57b88b4840319741008656844722b415188c883bf0ac4157822303bd3d3e67a8f4e9fbf11041be8cf5142a0e9a7d9c9131f26035255fc93312f225544c3844106fa192655f85728c5718ac32486b89b93239467a88e29a4b14740388b49097d192628e864897a7002c08581e300b918ae31586b88fdf23e447e84410fdd18ae692862b136e3edc6e48bd304ae39ee4ca8fd29b9309447d94d2583d237241b38e351d8611c40cf8e7b0a2e12b40228ec3163602740958d251fbb38f40764d2584a2096c6924fdb91f22aac48147ef91f21fbc4814fd9927e24e455589249faf251426b8f7a9fab33ac35c4fd391ae3f4614589089f27135c49c4dc98d7207a42ca8f371b920daa75dc2f511f5155e2ab8c5b8cb22c8612488ce860f35ac5e5866683d30c1c35b8c5b063a07a4650807116920f646658307033e3efc2ce41e9860e07a42ce4a09812600da0f4cb2118b60c74183819f13ee07a42d28ebb07760ec45048fbf0a552c8659083070d6d2c8662d831d1f260c1c28d8b49098a3ed4590849d07761692590cb2106e13f3e2da82370b753f3648b89b312013f2e7e58613120e2e8c48e4fcb92322e8c4814d03801635d46b6800d1a06385a5efc64317bd3f267db806a9f8f255c4a388f3145e22f204ac4bf07ba11c475d80951f8b01bc3284fc3923a035447741e38c86078c2db4fc1821e01a27dfce2f13ee147434e8d110b6e08cc6b54a0993ee122c504851913e238442db858503c631aa0f4c9f7088e0dc4177805b0b7632840f48dc49d73153c4d08d629cf71a947dd84be9c933b741a28d391a2e19d43db8a3f1d723a4c2a78ba50cde25fc724894082c739ec71a816308e13eee2158b4898b70c1c35c43639cf638d4238851d1d850c1e1838faf0776316c18e868d0cc63eec1b1849d000a04e4175820b1bb13ef617c88f69f770bbc2da4fb9988a0ab27dbc1e90b6d07960f285ba98b7316c3594fb5897e058c2624faf9926168431485b498b70c1c7d7862b088e012c324c19f19d502562608ebb0c92025462d80689f5f067c675851d1f5e3ed41dd83b11f320ef47db8b8d19ca264a7dbc05906e211c405b89929f6b094412d8fb384ba34927d7c3071f5e16827d8c95712f62aac49a4faf8b1e3eb66498b469f57254454b8a4c9f530bfc47d4307860e0c747c98fa90776)) (q (ReplayFast.packedGroup 6 0x26044b78e550b8e36a25d5c6751fa21edc3da8a3f141e3eac77c8e83175639ba791c53d20522b1a77ccf1917563b8a4ddca6905ee244a256d063067e004c4dd84ad098a328477c431f868a3a047918f191dc62a5c29e85c7063e153a52bca570cea1edc3da8a3f141e3e7c34b407797c6094403b46998cd61ed433a8ffa8cd7283c53a8ff5126e25644be8c69155512b635c86b30a36418c19f8ca1001e145c00a8cf11376004c2628bb100ae07cc09580591f6a0cf40cf83450cd612b41ac858f10b640f42d0c699207512b631c83730b4216140e18e3d008a058c07684ac8cd718e400a834506b60d842c384a9008a19ac11f81c904fe094407a8f4f1fae26327a7c6750f6e284c5108fc71f723d3c7a55059924626441679058a0df135c6d34ff59fea1a4a724c5c10a7a183469549bb9376418c19f84c505761a3264cc98112de261c2e08c989bd31a341ae8de89a7b23b414c88b69377418c19f8cf1098a043465086b30a36145c007907d137639241ac85a49377418c19f84c5021a33c435985171942146c007907d067a004c31c8b8d1376163c2c28233038638f469e84a9008a094c0618f749a7b0cfc262810d06ba017415d89db8c6e37e24ddd07d09f60d145a590811a7a064483d8357137626344ab89470cea112c3da8a751f6126ee42d89bb130225e4499906f128926ee33a89db137541ee02e81e120f5420683e83590b4141f619e855d06b60d7c02e81e120fa168c32382bb0b0a41fe1168216a0fb07842ae907b84960aec10b4c99930225bc4c38c9917492bc634b906b15e2377283cc9432096351c4a950778466161283aca7f120141ce6da861d05ae25ea4ddc92f137641ca787d03f1e1d41ce4a0897512a241c62258aaaa0df171c694506d91d223cc81f88eca0d729fc4824cf1994233c47e7800ea0d323bc4a989432096241c20a88b89d1325344b6897315c63a22833c975130a24bc4a8897f1d9a41965718a409ea719447a985891925418e04a825f208e418613090610f55417e82f87c2a0c30964603905f850e1dd27d7c3450b2e09643ba87ad180e11041be81b3074e1cec4fe8a751f5d352616185ba8573098415c806b1a911ece13082590f654176823905b97c63d7a82cc973130a40fc4c850579d9a1a4a82ac981131a40fc4b74faf955619bc2b84e4d8b1e3eba51dce4d174a171c51d4b7795e218345bb5053885a10c42c247b3932a1eca828c25f209d19260d98648938f24bc4e3897e942b0ea450a8ff68d9b170c3668b8494c3288c5308f509f4b3a842a189771f4a25ea51dca3b11b1413e035806d00d23cea6eecddd120d413617c8902a09732144a1504985ae2e12823c25301293b6e48082f91db5411628b86b2a0872d2c76e900d0a9e1b4451f87cd0f3a3bdc46c897b1312260c3058af4a083135c4a0500d96963b744b4897112da233c4b58e930c16092441e900ca07f192c4d08ac6a07b3f444c6503b930240e615288d2a06f0a944674d3d90b6154c69e8b9b128a135c4c6485b90b625c26d2c94f119625446d288fca01724fc46489411b4a23ea7d2c2b7166131560278b84863b182c70441e998aa01b40f2c5b51f9e194204ac1e900222e4c0f2831d0d1a19dc356900b16be0dc41b6849d02c616447da809508523e94817c873019a36527d2cfa51ee214aa805c1e517260c7434682e9000a0fdc1054fed9e323b6a73bc0cd1fda3fbc48b88c511be18341c9436f8b1a1ad20f2c1e906de2e4c81785990b36324c0f2452780e6149a738d00b17323eac5d3861d1cd9331e73b8e61154639c4663503580d601b40348d02a06725ec4b8898911b2242c818c6130f0d402e7d087d9165e2c2c62f8ffd0c96402a1b7c1e917260dbc2cc902f80221ad2805c90105fe3b6a5c9c1e91726402c272868d06d219dc0028471012e001c12d901a9ccb1cfc5858e6515b62b348178e5b12a540be585873f0fde287c0d9837d11953ce679c89489be73cb46f980cd121e231448c891d11ee40b61be8ae30366184c2b9502b8fae409e51085109d733ed471a8b4900e23b0a73fc9051ca70a2c46947539f9e33c43a94b9383d200445c9444791b60a2c48643b98b123cc20d5c44b1f0900460f481ab002216242c88c9306da07941b741ab8d4e07a2008c1e9088e00440d583b899d3365446f43b999260db40f2c4031f6a19dc23841ab802207a422386ab07723bcc0f4819f088e004435583b905da0d1475c84c91bc606ac7dc87cb165e3abc80f8e5303ca3b74745896b119e33a447441e583ca39fa0d5c5b3031206aa75cc3bb0d560ee41a2847120463abc80f902710e63d8429d85cf1d7140a64d0854ea04f025c12d88348773167c1dc902591b20944774c28b12150ee61a283b909920944774900591a23dde14589029dd3394c733c8d50516241a729cf771ec13186145890087730ee41d883bb02c611c43d1825501661dd4035806904a229661458bc0944f3ba44774a1f925e0a2677788c6802307a422385970b2615740cf8345202e0bb463084c9144e139c2368de31e3e16cc008890f1242246448e88df12260df422082d7074e287c39e4011802240147b2401180222354145890704b6097400b40119e3e0bb4729887301aa1f3c3b98eaf008a0044131809d0136131c27d851d0a362e3400580ef03c60a2452c4011808a) (ReplayFast.packedGroup 6 0x1aac25485191d962f747e785a5111a09440718b8d01ed22366c98bae8b4b09640f082531cea0b1473582c71db640fc83688d3050e2412254c12b00ee164c201859906e6139423684e708ce166c00980450b1a13ec1a284a90b4a35541288aa5171a03bc74345a589f6132412c82531dc62eba254c12b096e2d1a20ac8c706c70a2c47c407780ee145c254431f846e41da03bc12b063e01dc1b184c9068a345c03b812b082a17b418f836320ba0cf427d84c9068a15741ad84a90a36147400785a50c8e1614345823320fd16962d2894512aa25e44c388a1126516962d28d4712a6290c49345a5928625044928939162624fa254c6b700ef0d8c2d2819f025612e420a85ed20ba12a460c8699063e13ec201834500ee0dcc2c788171302263c4bc896f11ae364c30e878710b70944484481797c60a3c128899680ef0d8c2d2819f025612e420a85ed20ba12a460c8699043207dc18f84fb09920d6c2c380771036217444b8981128a263c4bc89331fea150c52d87dd0ee630f45838cfd0a6501de2c3836309f601dc2d28415033e04ac25c85ed20ba12a460c869911b63cb4359c28b0d5f0944486469985c62772254c5a502561054275831f06c6417420184c9095116963548414895313ec1a284a906e6163c2d08f7b0cea1ed45078ff512b2351c4a445a184a6096473d44a9802613ec1ad858709522e3434c804504a609640618f9a882b0c7c1b1812b09920d1420a85a10a2e1aba2d0cd391b8641e433a87b7142628844138ff6882b41140958403063e13e409e813b06c641742648345082a0dcc2c78a1110b62e6c2d082531d15105600983450aba0d6c2c38a11082a09d47bd88891f7110565088045095213ec1298259154a03cc2d288f1128a255448484151175169633a87b7142628843cc8dc8863f41741b083590b4a1acc09584e508ce41741b08363067a13ec20184c9068a0c7c7cc8519111a094440b488d89f60d1440b848f01ba09fc70789a9123d205e52b8e80863f0d8c09584e50d6641741b0846d09ce119c1ac833d065e005400984fb09920d1418f88170c722e344468251154a03c44c949a98cea1edc51082a11ead223610c8263193e223448fc8f1131a247c1689054911b2d2c33a87b70f7a1efc51087630e821e243b98fb919aa207c430898312ae25c449a88f312f639f4299853108ae06545348af9028a104c4d4431f86c20c7a3d9cedd1d02392c4468c988d6704ac272846720ba0cf43d98f990d651ece095825920ba11b4273846706b2004c5528b8d008a3dd2256cf6902550d8e82e812b096e33bc7e7800f0a3a2d1c35b435784be1eca095d06300260cfc0b1812b1ca90726696891082f324d44bd8957128e0df42838b4482c71a342628ca105763462095c16320c60cfc67884ad002a004c0cf834506ae3b7c4db851b0a3a145c5d8800f00ae07cc095836306b216440bc81c904a2404c4e7901083932d2c76e900d0a9e28fc3ce81c9047e182471c8efb177b2bd446c4363936e2ec402c83730cee0d8a095c51d136e004c5d8812b1a320cfc7da8517002a0d142ae835b06c23be45c2c2510b122e1433b8cb0890f3a742434b8594c23f7c79782d1142a2e143e68a6305322ef25c2c511170a412a77ccf3d04c53b7e0b186b49da33d047d08bb50fb22c2c62f82f7059e3d1a60cc5150a32003a1aec4310c9d0d5e831833f098a0434650816309f633c42568b8d1832146c28b800f06ba0d5a746c2531e5d0d5e7468edd067a004c1a28ed107760ef41ab859100ba2d2c806904303c2153c1638781147e096412986370eb21e7471e80c3042e03bc6be824120d219643058ff69da33b742cf80450c8e161433b81c319ca094c7858d7313621f2c597824b1c9d3a361a2835b0b120964022825314c23cbc33b8ce501f628548348f850b86112c4d88fa50fc53066831833f098a04340b184fb19e212b460c835d1da213ec1a28edf0b2209647464edf868a3bf412c82531dbe2bc2768c35b0b1209647a0825315e21f643eb8b0b14423d1479782d71e85306627d833f1942003c21885151da2096460c4ed1867a00541a2836106b2096477c4e9589ae23ea60cc33d002a0d143fe8c191e82165c7684c19868a415c3ec87d70fba2cbc5858a210ee63d1460c8edd16963a5260cc34506b639944bb8c19127e0adc5874ef98ffa331a71cc97f1d3a38e44b64edf9dba1f643eb8b2f1442092c4b88edf12d9092e1258ba511d93b7e4b5904911d13a3676883211dbe3b6c81981271bb90d7619e836106b20d7402e8c4d83c2167c15d8637042e08c4116858484972e9462688d282c7418c19f824b095a16642c9816320120dca6c9cff5019a1f645978d9282c712b433b81629d0f416473882511aa9058e2569063067e33c4125859302c5355682c8d551d1a1f647fa424b895a1ab425685930b32092c831833f0d5633c42c684fb068a3bd412c8edb2016094c76d8b4b1cea3a1c3bc86d109ae283c3e68b3920d5092e256867720c60cfc262810d06ba0174256825919421aac6788593067a0d141258ef91d223364735424b9d96092c0f082bb0c6e085a77cc58d0b32164c27d82531dc73b6c73a8e8d0fb21a4c83590731e1d35564c1893512f6255c771861d1aaa29a2741c53d1305395619f84be895b418c19f84ad097d2eae5d5891f131a))) (q (q (ReplayFast.packedGroup 6 0x1ef439187410fde0bd415942b1856225e44a2893312aa0df4220844b16750ac679286750f6e1ef439187411fc60b24158470d8d6e004409583b1073e2e4c1ad87590aba005419f85ed002613ac03b84c7022a01bc386855d09920d140fa883d04a23cac3c0483d880634bc6fc47819e6a39e23acc12b073e2e4c19f83b109d601dc2638d87188519a617b8c668b67246c4918919157a23da2d1c04501d912b6465894f12a223f40d98ea687630e7c5c9833f00ee04ac0088d79098d0e7e00880770256100c256839f0b2e3cdc3538e50873f12b41cf855d0256067c1d885ed05c6168c2d98eea8b4704ac03b8321097612b42d1835b073e01dc0cf84c70226097c352806d00d619322d1c39f0b4519264c389431d3a278a254c44112490ec6256839f002201dc0958403033e0d1432483bb07620d6c7cc9047095213e408681bb1b5a1a92254c4c909511926008859580ee04ac2018f371ca112b61cf855d002201dc095840309920d142568597164a011479b833d04b2131c098811100ba3bac12981770cee3cfc6728e63144e16542238e650a0e1f6457845959cc6256449388af1cca110459144ad873e1ada254ca1117c63e021cfc55d002201dc09584030b2a3cdc1b5833d098e04c4088805d073e0b8c3348663077237e21cfc0110256100c2ca8f3700ee394215ac8c9036623ea077c79911d9004603b819f01de33ac1cf82b500220d642cf42b5895201dc0958403073e332c1d280ef033e1a943048ceb09ca132412982b506b2097c83042b5868a324c2638d4904b23b7415a8957126a25ec6d08970856b0ad45a5883d0f3a12461428e42873f01dc077819f09521a943048ceb0256119c1a2859706c23c7c04a825f04b2098460380170faa1eb43d3877508820df432440ef895201dc0958403073e332c1d280ef09ca139c264834509220254009833f06b2131c08a807103ca2d2c7308aa30efa2232248c4a900ee04ac201839f19960e9407784e5033e0d142488cc706420d64089825f206912466f1849103ce270a1cfc4a9025603bc6f1846700ee100c0cf859706c2093c04a82b90642044c25d8111095a0e7c2cdc25f00d512b612f83a8873f13d41cf84331c2e00346b68e071d9a005c3d687af0a864192077c4a900ee04ac201859319960e942cd80130b32011464984e508da139c23384c9068a131c3ac87811b0e04540ab80ef20b239c41288f6d1fe212b23c0c04504b2044471e817701de094c7488edb1b4a141c77147598952164c2cc8fac8b4b14ec52044ad9d7a3cb47dc8a85173112a60958f79033e12b403b8cea8923378c15cceeb03ce12ec1ee825f05720b121dcc1e11f450ea601d803709210c86263825f04c23c8209dc5890b220dca07dc5930b320dca03bc077025612e425b84fb033e0d1425480fb0a2e145428c83a907720eec1d885970b22123c4f881e502761d5c12884470b4a2d2c7668fed06422bc43ec8b2f1616153c6a985c111a606cc482413b82761a642f6413b899204ea1dcc3a901f6146428a851700ee12a409584b9096e13ec20184c9033e0dcc1b58589001e07941dc85ed0d321d641288f2d20ae1f743b98f891fdd1d6622385a515e21f743b98b0f0829169646a8977120e06cc59443b98b1216941dc82511da116967a084c904b2415c3ec87d7161628847a287991d190ea609584e501f6145c48f40fb80ee0ea435380fa890f23244a0893d0726238a0d5c90f1222228448c40fb8752147428d8077095204ac25b840309920d1424380fb06e60dc42c8800f1f9e40345a58edd0a9e1e0436887590f9a04ec2888f5c8277403476e8b4b0a9e1b443e6825304b2410c73a82d71efd03ee095840300ee0ea424384f9027a04dc09d851d0a3612a425b83450aba16242cb8b25002600540078fcf01f62e1413a826281f729840228137027613ec264825304b22a9433b80ef142a03ec83481ab1661121e1d4851b1e1a14740cf8077095204ac27d840309920d1423384e708da121c2d285911f7e0db40228edd0026003c3238c9f171a2a940778867135222ec5d28e531f3926a646c8997854622f2433c867119d22ee3c086d10ee61f3433e88ba8b4b12a41d484870256378c28e851b096e13241a285a500220d640078bdf1dba2d2c27d883d0eda1e144de87cb165e153c4958b0f12d91696129825904be09842cf835920be3702243c07709f616241b0809504be098400b87d51f5e1e9a1d4c4a900ee04ac20184c9068a247c2f684eb09ca16942938013002a0ea41b983bb077a16447b58487131f07d40428757000a085c1288191088e2d2c7f68e15202a36923abce771e59121e5a584fb04a609640618aa501e6398c7358edb1c2a36942258c171d0a1d5a1d4c12b123e17b42d280150026149c27284eb095201dc27d840309920d142ae85890b2e3dac0228f391d9a263c0fa86930fb21f7439f8a7716161dcc5c68085042e001406183a901da03147c4848687533ce47668f8f07523c5c4dd8ff8931f04ac48f84e5095201dc2c484fb0b2e16942938f6b1e72011400984eb068a094c12c80c3154a19dc0798e631cca1f6482b491f89521ad245dc935161e2622446ce8912d1169604a825f04c226e2254c077025612e425b84fb080613240cf83450b2616642c6859b19960dcc022801308ce139c2368de309ca) (ReplayFast.packedGroup 6 0x112c3734b1f85423fac7498ba92081278e005800f13c52c4e1ef8cf086e3015c1b849e393c61eea57ccaf912ad2c0612b806a95f33d2c516891295ab1eec4ee89e2827b04f4040404d8d420134263421d8f12298c30b8d53043a1962564cfb508e9065e29d89f9032e153a561c44b18292afe089806c957b2c1c0cb4aa587be01aa551c5071b8d2a2e44e8a8b11ed2a1e234868c94c31a1c10b4a5b849a0f024e7c20d139d295e10a8de293b72db47c1436791520d9c45c462f915228b445e444f957630fc373426984d2154a180c44b11f509a60ca830115861d8a046c5ed096e3baa030c53b0d2a1f643eb8b2f166a2c2c391855308ca11746a9808d089e01840be86c504d202ac3828c64865b0b24582832d02e2041a16fc507124d01fe03f807b0a71089e317876480f301fc03c888506fa0eaa0a9c34f0a76142c28689db09ae34a40a985db0f962cbc59a8e3682a714ec0a982df15761ba431283010f0a1f5c1134301869e28fc5098e368257142c28683b306022aec09586948d2301b41f1406188a201440be817f1aa61a4431282b3055a018408e8c7a8c5f0644317800c94870054706462f8c5e3eda51dc3df041928565168918942328b448749e3945a1da24eec4d70f911d3608684c688871d34221490984b2242229ac8171d3d0b6e17d82da88872694221816f0a69276e2ec89b71343268456449cf9bc637da4dec0cd122d26ee0058c90937300143464031806600c42b844e18bda37da16fc2df09c100461a28b1f00210b6e16d8cfa936f0d442ec854e93570a944684417882e1fe214fc8ed053e234a4d3c8d1053e23aa4c7c1991a750dbe3c78a2116720dbc4f3493381be0e2c01d491f816611d245dc8bb034a17b464d48bb8422179c0d1800507b23712446c5ed0d19216e4bf8c2b0cad20f644e88de852b1a8c14a47ed923a26cc48347b38f261f6a3c0c8d70516216a2d9cc5f161a16ca3acc3df076234fc386c4c702621c3a35bc2cf1c111ac6251899a8d4702d413a46638a8a15b21dac493076a1232273c4e71bc63222324c2570f4d18b612b87c286e302ec1b8459d84ae1da22cac0cd1231163e1288fa08527231414988f68abb15640084557965a2302208c6970d263774309904c860b150c30588270d9e365c3e587cd0f8a113c2288b0b14c6283c56684110d2a0c144d544e79bc613021edc9350777135c49243b987b6131a15cc2111f2e0ae464d42e185c206942f643b187be0d0c2da842f03c90e7e543869486e3378c23a436f89920f2425f435784b2301a161c62f0fd90aee17882c48497344c249419f801e27c460d419187ba18b42da412b8c4a1ba204ac3db001d016e02d8d8a80ef04ac2018011012a16242c8836d002a004c03b813b09ca378c2738c930b1a13240cf8345098e03e41258d87022a01bc15d8e2f0d4a07d430485770506021476e8191130623644c4897104920d5a0c8cedd0a223d8c3e587cd0f8a2cbc53187211f3a0b0c0c88217058e2f5429e8c5b12d90b0e2ab8ee48577004404a812b080604ec272836e8497004404a812b080604ec2c48591192601dc263836d002a13946f18ccb0b1a13241a28d4904b23134129863705760b0c76e87fd0562085c304864504822ebc125867d130625c41abc53d1f4d092e3e587cd165e298c1258f1c812b004403b812b080613240cf8345012a38bc675835709ca0dc41b98e991a2d0dc604a8077033e00441ab812b0d1613942f68e2f0d4a3eec3228ceb1b7e15742c58449010a00541588d1486af067c03b8fd501290ac60078111098d0256008812b012a139420182b106e6163c35b42b18d46004207dc9371072262a04ac01100ee04ac07d82b1012a0d5c72686b086af100c665833f098e04c46c38013022a28641a28bab1d010ac612982b1067e0d5a158c2b100ee04ac20180fb1996119c2458de309920d141b88eeb134e19bc7648baf0f6639a47378e3b15aa260a1b8c2b100ee0044095840301f6332c233848b04a613241a28e4d1d02096476a86750f6e1ed451f8a21141e0bbc51d80ef13050bbe737907485630e7c07dc0fb06c2417207dc0110b161652008c3b107721a9c1d883b900ee0044095840305620dcc1b88e9901f60bbc26384eb0bda005400984c9068a0eec08a807100de07944c743bb80ee0044095840305620dcc1dc8e9901f60ec417785ed09920d1477582591696094c7358e151db636942258f0887730ac41d88b0100220ac4177812b08060dc403b83b1098e13ac00983730776332c26483450772122c08a80710b3a079468b459d80220ac4177812b08060dc403b83b1098e004c27583b9022a01bc66583730776122c2f684c9168e0dc400a8345169607d45cd859d000a37e40c885531a1d16767958f7a87730ac42ce801105620bbc095840306e201dc1d884c7022217b41718eed1996198c1dc89da87630044158839f80ee35ea158c2b107621a9c09583b100220e7c5c98077056213ac19f84c71b0e100c07d8013022a01bc042801500e217b42ae819f03ca07d410b841f1a5d0ac61cf8b9306b60cf419f832f0026004403b812b0992067c1a283b109d6131c07c811500e201bc3868dd70d521a94304864d0c92270c0e882b104a21d6440d889712f22514499895512122afc1be84410896228438a850513b11d6679286750f6e)) (q (ReplayFast.packedGroup 6 0xc1629a85970aba1a940f783a11016095c12a806b1d2d07ee02281fb060a182c2e183bb121e1adc46343bb9a5a3adc49c4305925e25044a88b571676112c1be8f4318561f2c3e78b3514ee1dcc57384830a72027c062816d01da33ba0fdc97f1d3a412c2a187e30a2107260fd81c90b1e26420e4c1fb0a6a36b42cb819904a2111c76687d303921ffc43e8925125e0eec47c85c30609072676687d3138e07242e18ecd1a5a23ec2548b2a938f246c59d81f88fa725fc46a89071db21fb23acc677091514b6296856c8d9f419c4a8866f138d0bfe4a98e9d1cd233820fdc5351b5a165c2ae819904a20bfc0fd898912ae24d446c8991205a242a17fca6f0eb236dc24f8e2d088a124a0fdcdad0332094422385350b2e094417f86130aba0ec42df86cf03f61f4c48941fb8b7e184c0fd46cf85be0eec36743b18ace0ec40d281a31b8a0f745808651139d2c9e5858a771272141c59342ff923a254c74e8931120e0bfc53e4dad9caa36b2730c67714dd395629a81991c9a167a729c34f126d39462cf85351c9b126c4ed4e4b8d6e2322620c957089614ec4c4889b10c2207c49a834f06fa11046bb8a23167a1414284873d0e7628fc4fe89fb0a9e16941028c409b5b36b48124e399a5a25aa5c9c00b172538de4a989271272388e2e78d28839b24c4825834f039a306a6d6cdad1c1f23141288e0d851623da6d6cdad1c13233c1288c609b5b066412886d71cce173c03a87cb20322b1629d8c568c971a3c35a41998a6a166402286ab03322464468864b1b920334128890302b20a4445a464b833214d4355864b0b292a3e5798a551429192e0cc897b0c9614d42c98599200e04f429a86ab12fa2464359ce6d1b4d066629a86ab0b32011454781991b923cb446d8251121a056474741998a6a164c3558a8f12e6166449b8949069e14ec4c888db09ae1acc47a8199053a405445f828712b230d448646b38a6a1aac54786b311b52a3e29a86ab0b2616645628921126a36b46e4895706fa25c429d88d9019a0944547890a9b5b2b1429a859312e214ec2cc89210c961aac066813d02f12b1629a86ab0b3201142c98dad1b922b1448b80cd1dce37de1288158958b166429d8df712262314487837d0a0e2b146fcc25120412b1647b8ac5174d37de02280cd04a205644c94dd5918e0a8c4554159817212940ac4dc9892e29ba6e1c185007136b629a85930d56166433b8a6f1aaa245c7498da19cde369a6aac5991a6a03346d2825105ee0b3c6d08d5508961b5a6d2c3bb05be369a6d0c2cf05ee29f46aac807110a211c0bf89389a6b244c488890f1fd63682547ca8f158b2c345624ccd999a232a09ec25504a204f468984c7097e04c402d85e31b8929be6aa848c827b09546bd84931e7e202c6a384c114120f6402d813d09f1192e29a85930b3219dc33280770c962464468896912ea24b44bd82cf052e40fc475834f127e0a8c4cd88b48c9714d433b83510b262d2c2cc864b124226444c189351e2222743ec8b0b15b629041ba848b12ad192e33280770a6a19dc1a885930c9611bc2648a6f11b60a5c47a899b1a030a8c45f4a6f94de0a843e28a0f17333eac30e8b9894df0e941ba82a10f962c2c56d8ffd093239fa4d0cd351481192e29a859306a2166477a8d9916962c7c3e587c5165e2c2c5078a6f00622684325892f1ff23402325c64b1236223c5ab8a9702fd26864b58f191a01192e1a785c71342192a6d0c507160536664a38911128224f44a486710b8e07ea6c9c28b1209362e00980e29af33ea44884d558916344c6a34d499b6a23d2371c92f0c3a24da338c9410c3a25221a8c6ab0a6906d658581b4836f1b8c3c481b594821052048c53b08961b8c33881ff0f120d441a4856d0ade06d41c181b713b202444d24d47897e375426347118112112c16786810f962cd43e28ab301561b9c2a386c30d7e1c0c37086fb020e175c68a80d2833b1c440ce4d2f8cb21e363c6879a9a2f135c6cc4d15859e01d417a8e22975717b43438baa98f725dc74e8c7b12fd343e80188de99fb10ac1f14cfb802a3e2c04a4cf196363d6c02c83e299df05cc45b4ceb929e182c4a94cd596c61a32665c0711e51331e18886a4877301c41dc4ab191f6237455888a6993326e41ec85b4992f23a429d88ea991310bc215834300d91936038806f0c992e3e3208b8e98f7150c3734c658f1e28847998c5f8992412c8038b3b097e170c62f49c39b6e062403481a7021e016c260470d9ee217ae69f805b0e19082638685eb18a608244e1470d87be34fc3868a4298bf0f245d94bd39f6e2f4c03541ef80e60f7462d85bd031e07ba5d9c5431765316e1ee820c989b0f744184c43870630fe1c089d882b7056c0b280f4983719f434082cf1b112746005800d13a21e5a60ace9d0ec5301e20384be87732c6c1dc4bdd84c201a25eac3f9098d2eae0d28566939f16dc0c385668587199416149b787ba273a227c5e3032105fe29d84d70d021f2c59789b70f8a1c8459a834f13f634a423285db055e0ab408d817f089d2ea61678a210e4601d415685bf192d2e6e445807910f92e4e006800f0f2d2e161298be2965b2cb44954b6d80260f8a59dd04113052cb64b4893d20e22532591c9251646249a594c9191226243c74d8aaa8feb24fc49c85a512491ca63fa800f0e512c9603a89169647) (q (ReplayFast.packedGroup 6 0x1a9c0f74b3d86fa110459e4b45922e231446f839312352b8e4a688e511960e4c4a84ac395ea23020f7c04f0a6a07bc2cb8e6105ff164c2cb82ff0d9f273c2ca8f2d0c26033448988c5121e0df428384411ac90bfe2cb85930aba09441d882ff088e06d482688d11852092477041b59d9a1b3c2a181b50fb22bc444e8d248763179c1d849c9819a231447b85952062273a3fac8f511b60a7445f471592ee250c4b6853b0e29174e72788e8807b2cd439f8a770ee6118401e83ac84d314ec30987f515c62b0c16f85d30ba20d3c22089c91226201c4428847113a1f643eb8b2f04d12b8e472886311c12b0e3fa853b1a560b7e49382df15851fd649c8ae30fe907be0f7881998da033414b88c48e2b254c7348e5b168909e6667845c842b231c14b88e082ab23d449b88db18d2206201ecc6f0a6e027c01e815483df09440f79004840b2e541328205125625cc737893d183a2532102c53b040a256449b8c69129224341a7837d0882280438a873b13fa09e456742058c2605f44898215121d05f6309853b113a1f64597873f14ee2c2c5cd80310fea15b42b785f902fa0b7c49388f9188631620becb2f069e27ec2a7820502fa01443774b958d5a25b4498853b0d5a250c60a89530eba39a48384b6f926e34ac4a44a29889629f2431c5071aed085657185a4817f02fc10a47d39d9a1f4a3ddc9131246245c462891b0a0e09242e08b76860b17045ca41ef8a6a013c3568e5103de09441828923122e231481888f6860b0c14315470d8c26141c101462b91b6233c6668613113a14ec5f8430598c20c144ac903111f90c16145853b121a23ec309889d08962fc20f7c2511ccd065614b88d0809f013c0ca8eae817f025c05f4199927e25ec8038d60832b013c06fc8d104a23dda027c1ef1eca013c0f7853501be06642cb8305032a08247338e7f0c56170c3058ce6841323bc4708eb31d6a23b20cac53501be07bc027855d032a19dc23784731bc6025c62981a104c507be29a80df0aba06540cc8597060a07bc4c4893511b211041248997094a11bc2398de3016208247a889831616182c3cf865c8413082462981a10f7507be29a80df0aba06642cb804f075207bc315891d118a2f1c48d462b860a07bc1688455052e231c46588d318aa2a820f7c8ef147a07ba1d4c2091e0d0a1e5b78e4a83df237c4608e0b11d906560ca8f65033214d406f8597032a013c73388731b2a0c1429a86d709ae03543e587cf166a1dcc20a84410a7205b418c829d10c6011433b80f7013e2b9c14388fc832b066429a80df0b2e0c140f78989128e24d44ab844b06fa06540fdcc771305065606f819503de2364027862b132d07be0cc853501be165c18281fb0a6a066402780df0b2e065418283a90c5607bc321869f0c821c347f941ef8d4a07bc18883130e2f0a64435462b8a6a19dc31586430d3e190420f80d91fe518ae29a8597008a1a940f78311062611e64f8800b1d55115614b88d48753011446f88ef1182238c47088e509ae11041be844b145a1f2c3e78b3514ee1dcc57384830a720a8c04f80c502da03b445241958a6a037c2cb81951b920ea4027902e8753013c29a80df0b2e06641d443b58d6e23021d4cc6d0752017c79885eb04b609743b443a99e8217ac63141958a6a037c2cb855d009e06647608df31e5a082431540df809e065406f901a832b013c779804f032a2c020dcc297119d0656027901b0332013c1d483b51d8e407c811853504ee173c29d84a10746116403a8a5b0f961f345978b0b14c608745358a370022153c018846f08e613245148065032a1bbc22a84570d8e000c38b873103720d4c2b883eb08f232f2514c8c115ea182451e86a5062636c47618a288753013c0cc83a91eca3d844398ce9203e173c03a87cb165e019418c4ce191c62cee464828711f50ed60cc859e8753013c0cc8ac501bf14d418283b50936037c245838b04b60ea2562cef3158a2c06467829711d12b16808901f2046173c03a87cb158a296e6b888e483ff0d3c0ff4a51898212fc6898f3e939f3fbc4c5458f9312184c4c843bb898e083404e811500e23f12172cd7f11d106de2038606809f14d40db804f0aba0eec0db8de3009e157429a81a518a6138c2cb8dc904aa0dc412881990b1e02cc17283b90ace0e842df8c090792399c73f85431766182c3c881b5961606d425646b18fae1e3c5d9458f834a08542b342e580d201b403587288523202c1dc83a0809f09440db85350332167c250858f1caa013c2ff807706e21ac423784730086138c059829104aa273a148c3b9049a0f041a084c705ca2c6c32686a4809f09540278359077a056412b87750f520a443e1404f84aa1284358846f08e6010c26484e30166273c54a880b0d4a0dd4304804f13c7236445e82911215013e7b08a51009e306a4e7c03b00da296a4e3cfcd12e5270e766860b1309163e0cc86b4877719dc23741b7836e40920e4c131163506de29a8dad0b2e06dc0e483059cc214d20e4c5350b2e06640fd41b79b5a09440e485350b2e06dc53785eb093e38b46db8445141906de0e481991b5a094418286410c86182429a855d1cce165c36b84150742202c22084d700c616fc2b381a30c5a0eec3e58b350e7e29dc5858b9b036e0a2c46541b786fa112c45081b70a0a1514518848313b215ca1ddc9c313c5) (ReplayFast.packedGroup 6 0x158459bcf370db33f3c0c385ba8d9b0a5c464404186fa3ee465e87cb0f9a1414284873f1a860eac30b86e90db20a5c02045f18256013c3668b37189217c47f5892304a2317e48985071d3635145d345f1809e07bc027812b0d9a2cdc624870918be09542f582570be1317e26b8b1b145931260f7825114212cde366812b166e310e4888feb1226248c46f850718832d4c5e3c14911512cde36680cc96371f2c3e28a0f173231a44c287ab8a861bba22dc93918c6132422d4709915e22fc26b8c608d9b1aac3668709025609543d585eb0b391eae098812a8e131b3409588df0292400a366c6ab02561c241288b1b0292029e05385eb004f096c12e80270f55029e1678c651e861db43e587cd166a1e4c62f8b3711de1fcc41988a511ca23b451e817315ce150c36681d903ae14e429980a70a1229b259bc299116e150c63b4b1b82561f942538d248e1304ac38487e495632cdc7dc47a399961a92384c12b0d561b5c253870904aa108409885eb04d638b431682570f4601ac1458c90826309540278ab11882095c58d805900ae04c43028bc7097d310626084c700b60fe43028257178f3c842b04ab18c9a1a940b08ab50982131c02d83f90c0a1582384c70915620a646c24ab185ea229a384c709059e0abc07c8ab08e131c243e884d71f712ac626084c91f721f2c59a8d851a9a112c1428ab0942323ec14688ac84d717ac6db419986ea10d41df412b833225c44a3812b009e19e44d4897b093e129c62041cd849223620ccc1991c12013c33c812b04d6127c2538a1109ae07344bb894f1ac224b20e6c53b1c6e07342e78d1694230664433c2510dad09ae0cc826b0a76088c0cc812b009e219c58b8a11178e357c146825111f12f1e1468b0984a2241a508c8b91abe22aa433c12b0446135c60d87cb0a760664377844b115e0a34172c25111f906660278199162e29bc24f8d7d0332013c0958b1714de127c43385d309ae0b943e58fc31c462842172cb2f05ca0a6445c8b091155219e0cc855591c615540dcc29911590666095804f037225dc4b488eb129e0a640cc88b503de24b20dcc8670a7606e464b48678256013c80884d71f721f2c377844b129a239471b81ef18ed04ae355812a8497126c0cf816102ca092c26345d9927a279c4a0412b82561ad22aac04f150507be2538678827b126c66e848c825715540f7812b11d60a6445a8c35050a240a095c1ef0aaa013c09588f305322a0c45e412b83de155409588f5053222fc61a8eac825707bc2aa813d009e04ac33c84d71f721f2c59a849b093e1bcc2e98153106621c446f88e105ee05fa095c91110062204421893d11c60bdc26080f914ce389439187090bb2176c3eb87d102562ee20f7c1ef0d67401c35941ef90ce1554329804f09622f1c0f78678978f25244b98c6911ea135c5e3879883df2c0c26b81ef094e174c29d8ccf19ce237a581c911127a24e469a82cf0a0e137426d8da90bb60f6a2aac13d0aaa25ec4be90071e2e28543e28a0f149a2c0c4a74b9583b601422aac13d0aaa2c0e02786790936094452845558aaa219e490894712e226444ab8e730a761c7622586e397e22ee22aac04f096215547f58f4b1d26135c26e84db1292141c1678da90bb60f6c33c445b898203e422d43db9006220455d86ff12923d2c2838bb90fae1c8c3ec8a7705ee0f6c253822287b73d2c1ed837d194612122aac653009e19e42aa82511729155625381ef1886248a0f7cb0303dd116e26b8e9512923aec54082cf189104f609e804f09921acc2ca8679093e09ae45a8251051a240a0bccfb9059e365c3e58b2f0e3a155422d826a827b013c33c817900b6132424d849f027a24444908917121e3304694891b0b7e1b8c0a988de8dc7290c12a859c827b03340bc849b1ae2094409e89911046219444f897318ce24dc0bfc2cf02fd04f60bc849f04a2219c0bc82510dc6126c09e8fa08dc705e424d82f71ae213241678a2d03f21f2c3e2861d166a1c8437982af01f21b8c12a84c71a260f7c2498257006d1b8e3718855111e05fa6b8c179093604f46cc4ce79a6a1fec43c89131246248474d89170a0e04947dc8693149a1f2c31282fd166a29dc0d88c7918ab10f423e4b959a6a315469a8ce7188505e63298179009e19e20bcc4c91a6a2e540bc87fb10f2244c4918921122e22a4283812516a62e9c1288da282f3132469a817904a2174c29d8ccf8fea359463b8cce9acb239463088f2972b129c5ca84a709922c0a69acc631221054e8018d251ae63ee43e58b350de60a6441588ab10d222fc0a98da6999f255c7398b53117931de7dc87cb0dde112c6a64b0398c6333c6318b0312e23c6463b4b0398c634d44ab8e73160624d269ac2f718ed3496456829911c505e663186b3188605e42538ce6988726444b98c691885339e4f18da119ce369c2838ce9851a22ba673c7f710ea23f4092873882f3318c3598179199f25cc63489370a760d3c13c41798d66318c17b8c7712e214ec0bc4c779b4a368429d834f04f20b3c2258807110a211c0bf4c63928e252449c8c618a0e369a62ac7fb10f2315448946b3923225ec359897c98ab248c490891711ee314e0928a80988728b45e3c53b0fc52e5649181ef9a6a245a096ce731f61013e29a804f03de139433b8471098211bc096807708d23ae20f7c535009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25644a4897d1046219444f898b01f607cc4b9853b027a17ac49b84d909aa0df46bb834f14021414284873d0e7628fc4fe89fb0a9e2b3c00485a4827b013c0f7813c83e7179c45d8562827b07e445f826b01f707e47964091809e04f4541809104a203ea0edc969127e25dc4ba84911259076648e8e9d12a624c417b8a7c81f707e42ca813d009e19e4253824b03f203a407d81f3019a244c48d8e5f121d06d617b889d188a2c1207dc95912fa219444f8985131624dc305854306fa2a842208f390a5a2c2c28285090f3e03ec12482430c0102460fc80910496111c76681b512322044428888b127e253c4bb8f171cda25d4481889d08961f643eb87dd14ee1c8c3b98c6f08fa2cfc58380d1019e130407c82af05660b2c0ec81db0dc22fdc1bf86c284ff2d2c3b141b5809e092c0fc813d036a111a11fcc150fad07ce74e897f1cd2305a09ec091000607e412584f5065a130425f813d0792086c6c380e100ae04bc34682510b7e096c13e827f19e207cc04a823f04821fd47528ecd06ce1ac414c88ea8d631ac434a87d70f1e2ecc69e46b1952e34bc5d94367916a22dc35883668437123410d8492865b0cb412886c4865b37c40fc8e911422112c769828d065a22d23e8c8a511ba032c63745f19d3a254c45c8e69182104f609e8a508aab3f8448140918006092c0fc804f099217b434385f10122094454186af0aaa1f447668b4b113a1f6470a87d318ae253a3e9c7d1036b07bc0da47d183de17aa048c5f100061a1c2f6804f01221abe0d28562812317c400185ed0992092c0fc809104a2111c76686af12321eee48b88f70f0e2312357c4471d9a187470a8e63113a1f743b987d70f1e1f645858b4b04ca07dc357871182e60a8c29c8441119e1b3e52983750916126c20a46af965e229c3f5882b116e22cc3c385c113d21bbc5ca85508c3b22e414689068123132404882510aaa3b3430e86af0d9e1c1667488fc8d9f22743ee87730fb22c2c53b844b0a0e31bc3428c010a6611f4539843902e61b1e45a88a7116630fc6a946af927222b44a0850710fe2b6230ec8b91cd221fc44e4091969617b40fb897312b225244be89231046219444f88bf130a31a44c589c30b821abc048850915d517c612581f90be218743628c3502921b3a362c1f90d67033445482a3118919ae24d848d1266122a32dc94f04d225322f5c9490bd6262a30ec24b03f21d5a2f8c1f9205d17ae4b9895912fa31a459e89368b67262c3e989768aab1eec48e44918b8234aa125c6ad000507e6353800282633534472412b8fea31b402f84911221000e1259025009e04ac0018a5d049604c435a81df03f209442d941f9809e000c33c849f1cc6013c09580030cf2127c52e824b02621ad40ef822309ae15541288e7f0c3a07e22aac04f000619e424f824b026222fc135c28d0d5d04c612580030256013c33c849f0d5604c4128826b0bd611147168a0c8497000c095804f0cf2127c52e855504961ad4195822f092335f43fa84d71f721f145078d3d0c3a20f40fc90028497000c0278679093e08bc001812b009e1aac33c849f14ba12441258c650f3a17c2125c12b009e000c33c85eb04ba096c41a8f5b00d6092a2f8cf2f05323972248c0030256013c3558679093e297452884c90be23ee43e68a63092236122f8c04f0bd627bc0c48263013a026c515839d141915562aa800289bf184c593445b8806158221dc0d514aa2aca196c8b70a0e305a195c5df0ac2158c79b8ca8864b0a146c14003864a09440018f64864b000c7794119850a242a001c12b009e12c4001893f200e253c50a87cf0ee60464496843b12ee2c3c22085050a12037c4a78a150f9e1dcc29c87cb166a1f4436a87c50e421f345318a8f068a2464445885111d631e42b085bf064a0cac668832d0cb62f9221dc0030d561aca08cc00302563abc1288903051a052445a400380061ad408c80030be204ac02781df0876244c491850717322814594443b809e04ac08c800304a2116a1edc9391292249416782f70a0e2e6433587d70f8a1dac3918d35076610ec0fe83da88b7054422d41df8bbe15842b18f37034a068c6e24151a032135c51687cb16362cd42ef8d1b19e904662f88003019a029e7f5891312463ee428387cb14ee2ca2001ccc104a2013c09585f10d56318c00187fb10f23fac48988df121e24741be84411fbe0d141a585610b7e066c3e587cd0f9e1cfc531877307562b440a68538808341c424181510e21000e09585f119821aac63180a701d2135c7dc87cf0ee61f2c53b873f166a1f143e682cf04ee013c2588041000617ac12d825d0fa9000e2d386f314c6135c2a5844b19ea28e41a285610b7e1c3c08c8c7b09be000a0a6c9a31945000e379872109ae23845918c790a8a151c36280030d8e1c14398871b06aa011c1f581df197a05340834c7b889628e467a86f309ae23bc4988e5b18f241c41a384831a2e142437ec0d30a8e1bf2020c4d71f721f2c53b87c51f0a082422586ef147231ec2a1888f125e30ac02040a78256330435580a718c5330666088f705162312660cc630be204ac355804f2032112c26b8a2d0f961f343e78b350e7e298c3b986f319ea0d142b085bf082a399c26fc37d0882137c1d589a30cbe14e45cd8ca3848e1b6a648c6ef0a8639fa631c867202131860d189ee9893) (ReplayFast.packedGroup 6 0x1aac35680d504a213ec0a0804103bf16640f74041843601044ab8991145224d2020c04103f905064f1870903fa112c575890d1d2a369a06ac8f511e6135c6b240af804e219c471407d856a372a01ec6b5000612c406a893d0b2601f40ef85df007a15842b1852b06ca0d6c0d181a50446059c0ae806900ba129c05780f080fb164c4a3867900fa0f6a06ac947129212c42a58b031aaa19e2053caf50ef62c4203ec1490445009e0138cac808f25cc2f389848083112c37a87630e0e1f5c8388bb9126d009e03e84fb0962011c337802710a224fc408894f1232010416486a712fa3c5c5dc83bb0fb21f5c53b872318de11f415782ad067231fc047818317f10106013894f127e13ec4bd82b71232204433787990f9632f41d38b3514ee11f42078bac804f01042a1853b0cde13ec1328f01014e20ec48987fb1246245c48d80d5123a184c44a8693121e2ffc2cb8149004e3faa06ac6ad0b26310c19540a79872010635386ab01aa147428d84fb0082244c0a08920808309942588041014e12c4020853b0cde0fcc4b8814903f604621f9c53b074f19bc13284d71f722ac465e87cb00422cd453b852d08f9010638b8d73043235342a385450a763a8c26b843b172232f4434882b0fd605bc0b8804114d9035628e851b0a7619bc27d8ea1127a06e41f982cd0d56250c321893904ca052425489251fb20df43ae876114421d044d883a70b7e0d147db81e308d5011e03e8047129e24fc225891909f60354358c6e312f903564a78919127e112c06a86498d4e25ea166c00b001e0b32053c9531e962be43e78773161e249c0a48ac4808f01f40538047124209943538818814f0994066807d014e1b3402384fb0a36192435886a712ad1b1630584908d63112c35886c502921a9c0fdc3a1131224d47d8837d0eba1d8412d81fb14421d04511825d068a202c56a46c58d4e0462358c2650d4e2b12334c00b001e00343d6465b8d4e3d92324c07d008e1a9c6b946018532229a1f9c6a7128d0b3600687c882f3182c4a040a780fa011c05386ad1241029e03e80a7008e13ec35586ad12ae1c744c840a7808e1ab44a34047814e011c4898141922219ec7f584fb07760b5c0a0891d188206aa0a0c8791076362448b86810f962cbc59a8c79032d011e053867b09f61b341668141008e254c7a58fb30f9e1dcc5878149124d050633d826501aa3a742258451110a3d2c7d98847129a1f3c2e781791df61dcc55e40a78cf6099432981411fd61aac0538c4319cd050627d86ab0282011c0fec67b1e96369c4ac414189f612c44a488811272200c6d38bb91b520bdc26483f309ba1f643eb86ef14421c8c22b8a6703fa03e455d84c50dfe10a408381410a550b3633d826501aa112c7a58c76808f112c06a4041859a1f2c53b8b35008e112c22f8c7908ba1aec396835506fa01022fcc0ab09b2117a03ec26500f90536226814c8bd71a3c767441784c2414203dc07b082d16961cb8f8684d3194c134414d803a2f22098c07b0261006e00d814c8b3b3b0c6ff45958d1e2bc2297c44b184d14b601987328413129c5ad40518ad6082200fc01f00a1137e2158f5281cb057c072446d801e340a20bc01b0db50fc60a48cb0877713645b0437f801e274214ac29513290dee2368eb886cf00546e7433f8996366a196c5171bad0ace155873884d315ac4e1424b952a34fa10dc2ab0cd108161f3841683f30f9c3fc41f782ae3f920ecc2531b81073e19f8cb281ab135c3f180d483230fc41aa417d887214c209ec5e70ac504c60b7852f18a903ee284809982de14ca048c615134901f60018f5e80c30bec312869a807b177c0c840098fc63ee2001c04f000607e41258091001203ec12a8b1704a22944343803d0b3a000c0fc8091009e092c07d81f30012095458b8a6f04a229442f68687007a04c42648099093e19a409e8a51099229bc24f86490c2622743ec87dd16161dcc030871111650186309889d0fba1dcc3ed8a630fb22c2c39f8b2f03ee12c429d85f90d9e294c018807d069e11044fd8b0f06f60eb432e850d039e018209ec93f115a12a430981730a72291c44e4131809e092c00480fb162e0944537849f0c390266001809101f6092c004825503f204c469f84bf09821ec404c821a82631a1c6fd803d9a7e0f7c52184eb077500260fc80030122092c0278009026209ac0ec817d123224fc4a78f171cda24b44b4813d0882112c767834f0fb200f43ee417d8496000c04881f9001204c4027826b04d209440ec82b30c26099444e87d90e7e2c2c0be84df040a3d8429d834f16221fba0bec61311f224ac3c3817c827b092c001809103f2002409881d9009e09ac134825102790ace4888913121e218c48b41d983b225da134c71504d231c448c42698cb609a449e8e6f183a24aa135c5e70ac22cdc2b14131809e07bc0278003012203ec0f9800903f2092c0988251027a24644898e9b115223dc309850716e6371a09ec669027a3b3c49f894f1cda240c3ec844b14ee3f8209eca110e0a184c44e87dd0ee61f6453b844b1616184c2838c6f180211f453983830d8e0a34480853b0ddd04c648e89771d3a39a44b6853b0dc5009e7528d0f004e31d43098bec804f179c2b0835b068a009c692889d0fb204c459a8a770fa228bc14288a681f707e440c400983f202441258003009e)) (q (ReplayFast.packedGroup 6 0x1e92064c6a71de202ac0009011166a135c63c844b14ee28e467a82990de619cc0138b0b023204b4098834707460a1412c80c8868f152c5fe81af066b05244634131852e228a096c381066a15b2064c44b14ee28e45858fdb11f214245208b67068e1bf2055d011089600041f680ab11de23d42c986ad11e6135c6a28ad6815740441f68a770896000406480ab079e29dc09640ab966a0b5c26b8cf5068a04c41dd898b01561a021ddc593195d04c6585814907750326808844b166a28c41f68001026203243568ea487e713545fe40c994ee2cd444d89891ad239cc45e8fc711b2164c06480c708fa106c1a28383186632bc72c43ed9b3e19cc01386ab07b70a1412c8906879f1ab47348aab029224c2096c14902590eee3cc87c5141e2b5c49b8a69130904c626b8299026222fa193c6ab13110b7635588b88487210c4408803124a12a456889ff02de142429b42058ca61ad20cac4dd09b627fa08cc5d5087e136c32b80618f82066a000c673004e0464000819510e220cc3f988eb11ca238c4748c9711de23d42258c750a0e2bb4102876f160e0182102c38107061fcc4388a77161631bc52789d905f5065e3ec879f0ede065c29b41dd82de14da0cbc69b064e19720cac673004e0a1414b8259118504a612c8ddc824f0b7403240018d4e04643398027000223ac47288e311d223cc477812711ea04a416081ef03030e9c64a412991de135c3f9883310e223b47bf8a3d191a04a2000c11900021ad2098c79901572a1456b4001823219cc01382ab096204c44ab897b128e207c430889b12e22624225853b07b6260c76e81950c161e443cf8c4f0cb2195c1238243087202ac28483bb15da1b9402483810e361d2c1e785b103ba0604000856f14e2065a055c4390c1614ec22589a514da1c643a280ab077617e43bf82050ea216c44fe818113890f6e0f782c1074e35d20cacb2f12e226244c1889911b104c608c8673004e1b34098894d1d26112c1ed885f033606543e543db83de0e9c5c982c184c20b021d3c25f06a506565a586ee82630464366819508aa173c0988d0686a701bc28e82ff17b904c62e78b2f00ca232c26b8b35165e112c098845e85ff0f7c15842c18c8607ac2cd826787be16f20f7c51b19da0f7432089b5098e016c0db82c10b71066629d8a410ada313c1c0835280c314ec2258aed07061dbc3cf87d9167e018428986e9198a2aea098c267146d049602d81b682331ab435586530ce6009c12c811911ba21c43f988eb11ca238c47488f318a623d208cc673004e1aac092825909f6046417f81311e961e643e28a0f14fe096447e41318ca607bc2258199089604c20f7c2591675049635586530ce6009c0f788710fe623ac47288e311d223cc47a812515020bee12c88dc83df07bc33980270597096408c41ef859607bc4038885108e3d2c4a7894d0f3214ec3e58b2f166a0a6445781df124e0d3c6948acb0aa6176c4e041ef85961aac17f844b03de39bc0ccce9316861e6445987cb0f9e2cd453b877319ea2cb423e8531068a1664253819883df112c32981318262401c3cc87cb0f8a2cd40d88a0f146633d463c8a4d069e0bec0f741318a0e135c22587990f961f143e78b3514ee06c450787730de631e40308531026214ca165c6ab05fe19cc0138939127e24f41658259035613244ea8d3f04be277217fc9731292135c3cc87cb166a395c14c834f117e077c49b42cb8ce2250416b8ad7150a2b1a164c3dd0e9a113a15ac94918d226445db81f389ae365a0f7c50709ae112c3cc87cb0f9e2cd453b877317d633d45188a3918021b0422141ab9272251c47d894915022a143cc40d589ae284c5108cdf19e902be2f388bb03e615742b3408f8bda130201ec4b70bda1a1c5ef4027807a009c3c088f0807b009c01e80df11d501062a080230d862aec38182cb011e2d9201ec0410cde000c27d80270a76150c01e891311be244448b891b015e247406a89230c262254349890f0b2e07cc4908feb1a89035648e800309f609440d588f6815f0944057403d8082150c29d866f000613ec013803d01aa033435a8e0905fe07cc4c28ff50fb2094464840d5800613ec28d851d01aa1a9c00184fb03de094480c41ef90ce09447b281518a8e151429d866f059e135c34087cb0f9e2cd453b877319ea28c4573907114723164298808907da2ff206ac7f310e223944718c950432035435388f281ab151c33782cf09ae1a043e587cf166a29dc3b98ae718b211f407d8089087900f600184fb0d560354356803d04a214ec0f7859302a23d920f7c97120de25ca06ac8e30d5a0352020c00309f6010449f894f1232112c358893f1232253c0a086488083009c0208e0f11bd029e2e080a683571a9c7f581ab0fce2f1a057c913122221e43fd800309f6194c35689211fd61aac4918ba7024a245c2c98c5e8083009c057804103de09440664041a032009c05781ef0896086c020844714fa105411fc149132501060138003015e01040f782c9056a086c5cf852709f63d8411f862b074e0fcc2df83da87e71c3422343db9ed632621d3c44704d20c143c38904847f262c11f84108593112c27d88f517e2368a15ac0410d6a07be35381ef056a0ade12888f2856b07bc0a081fd84a223920f7c1ef1ec907ee24a8b0e83df40640a0c44b0dce1f146a540418006) (ReplayFast.packedGroup 6 0x3b3422086570cba16fc120868d13720ba4173840902ee33ec07b8a0901e9035e03c8047000613ec7e584150fba1dcc02280010a2a273c6708b0f01ae135c73a40d7893e110458784c90a6e05b407b80f51f6a035c06180590272098c64d8ab8887b0a14471441d86ea123c06b80370022202a03cc6b5008e000403c841d093609443f287568867126c06e8a8316ba099a20ec0790002011c00184fb0866127c20e4433808a01e4023800309f60004133841d84a210ec7528ecd20ae1f6c53180cd121e286c462426784a203740dec25d1d5501e6000841d0936011c00185150866094428c8079037a174c12e825b0eca0f7c0f285bf04ce10ee46d829711e9099e7528d7d0c2631b40668127118906f624d80dd091e099c12e838b037a00e2219c5e704ba079412d83df0ec910760238001083a09442cf8a830d65099e141825b04ba0c6c11a823d04ce01aa20ec0030a2a09442f3826b03ca157412d84b70ace11ac1088c9a808f011c35a440f83e20b121f9c4c71b3a13021f6c98311e626241c988d883b72d2c0ed43d999de30ac29b41d992da25ac459892b02e611040ec4221844223ea127c4bf086613a412743d3890e250a1e7c25111e90d7e15188d2814f1ee450d40798a2a1464720404780f2011c5a58259040a0d7c4be898b121a236c4c28269014d0d7e12c82531d9a08141af837d850a0a2c460435f91ba2414483839311850d1e2cf867884432d2c48289011206241c36288f883db240448285c1120d076629b8a4716e1023630088dc808f0004130825f04b2094c03c8047093e126c060808d0a32020c0ec8c19044213ec0b184c90bda12e434c82f303d90766130812984be2d540ec408d893629442748677185e3c841b584c7067a3cfa023c00104b2098412f825300f21d9404684fb1832011c26485ed09721a6409482f30fca07b63fa81ed0fb21f74585877302f6407c5878a1f125905ee6c888dc8253000403c825304b2097c130808d09f60d1c023c26104be1d9412c82530a96058c2df835f12fa262c48688db008e04a40bd435f9d9a0d5c80f8dc70fb6298c57a828511810d5e48289070302230a1a3c00104c2097c1298259011a13ac0618b8d07e1058e0b1868d07ae37aa046c76509161234046834101b612fc26384eb16f605dc1f843278ac21a341af8dea8443272c344868717ad0236245848d06823374263407984a62abc03c80011de6088475287f5011a098412f83570eea1e9c3cb8d0d0f0d088624f812d84be09843b2808d87be0234234868704410236589808d091101e635a812d0bce37ac03c868c863b013477540018ce6009c129800085c325cc48089711cde06bc45942dd92d2233c4b8831d12d50b2e4b6896912e238e449542b9927a250c4a48941060a2322102cedb12e507b6766869a83d3016402b8604835f112c26b87e68323015c0d284f2830309245bb417b9dde1dec57a412d8bd20f647e781e50ea63dac1e984c7022607a2055c5e705c202862b380770ac501e62f681e71dd63e5c026c4bb0589000652d8eaf0ce6009c00080790252182480880a1025a01346cf828505ae135c22580ab09f62d4c35582dd02921a0472d875e829f003c1ab40ab8d5637f4483404d8ce6009c304860b01560a1447682c1009a146c5c3404d85821a94187804d192902ae339802705f6135c2258805166a1cfc5188cf5053231e41a2814f015621a20a7c80514ee28e430a86170c12053c240848309f614241be8dfd087a23e40bd8597185d053e16b8b4102de03ec0a7876d0eee288436a8655033504b616588f2814340443398027000201e40948205025a060447a898b050a227c43284d7089606bc3e587cf166a29dc3b98cf5053231e420e80fb068a22fc1dd80a1130a0df430f8b410905060630486230c4a06046da8c750bbe0eec4cf81d88303141c26b844b0f322d4c3e587c50f9e2cd453b8a0f0ee631e451c8c6f14fe03ec6008b40825b19cc013800100f204a4304858f1322164c78885df194d04a630486ad0d4e04b44c58ecd0bce04a2096c6a70d5a18242a5860b0c2609a40238129825216d42db8f3703ce07b4235404d98b60f744f5804d0b7904a62f386a70b2e04f42b0835b06ca0ae46f5888c80f319cc01381290d4e01e43e5879f202204b44608d9f11e6194c57a84d71efe16fc1608b8f030104b609486a700f21f2c3cf9011025a209446c8a1b064d04b6000812900f21f2c80888250d4e236407f8996825301e43ec8191202201e43ec87cb0f3e19cc013812d068e04a42208ad70cba092446d434795ae06be4128990825b01e40008673004e0a143ec812d035d0cd668088da835f0a6412c88a683232b5c47a41298d5a262c73481290d35031e22080c6825b2b5c05040ff829224d2063c9ff0cb902265598a2f018e0fca03cd0110002022403c88f5089629dc2838aab11c2230415180fe8143052449b407996160324808808914ee1cfc59a80010ce6009c51880a106fa41c45b380790ae6141428389d904b22432050c299014204c2064c3810cc502ae0a48b9a81430a5c19a40898156404400080c9166a1a9c4798cf509ae2b9c3f9883310e22c2c53b873f0a9604b446081af014222940a488e106fa41c45b385730a0a14240448c32814305cc050819106fa2e820c8c6bb0e5a2ff40c8843f10f6))) (q (q (ReplayFast.packedGroup 6 0x9840268d7b062e0494001815384be016c8278e1f06860fe427c81bb063e07c2001c2610006342c007800d02a508c600080c3062e013411883990916126c127423189d2079c12c87c704be105c16e8e1f064208c218bc9d509820b7612c825f1c3e3cfa061c001018601cc16e85910442084a177c93d129a39bc406884d11d22ffc17742e185c224f216ec0c3009a000416e831706360e5420b431b809a093c000831700e601c420b80951af60d0a127c001062e01cc03884e906e6097c130841719120e5404a824e862f27dc0f3812485bb030c00082dd082e01cc0388095097d0b764ea8d3f04cf097c03641e184c2000c685800f001a00ec0f041ab8356238a061c0c30d6908ee2c0857d0476193a0f0ce1d060d030e000826703ce096420b80c30b220e341b340c384ce079c000841704be13ac27487c7009a094c0618259008a0dcc0f0823106820ac4263806f1c7a05dc33b8f74846317b40f3834309761a6410bc64f0ff9078613381e7000217b420b804d0c6e09642748deb04a6132418d836705620dd40f083170afe182411882170b7e0b7218bc1e1045a2982173c60d128105564b9853d02a90b761e9831715c60c0422582e705ba261429e8b6e84cf0004193831d0b22099a18ec327008a275400082590982099c1298677021a38f406180f31325079e2748deb0bda13ac23481e706390b9e28382e684cf12fc2608267082d0c9e27089df0bde1a3218dc5ed068212ec2be86990c9d0c5e4a98e9d1cd2262c173890685bb203416e88e8860323ec47c8905120214f469542e794f22a8a16ec93d129a25cc737884d17fe2a8a165ca01125d0b0e234848884cf0d0408882638b0235bc2be404d80021624026825904be09840a98e1f06cd013602686b48483005469f8f48809b00042c4804d042601cc11042278856109c2be422184b2347a109c57f085e1602026c0010b12084c11080ab009908862c482210bda021c1ad84168443130408689cb0ac20884346404d8bce04f4113868b0fc201342dd42278bce326c2b0822186ca37aa109c0010b12084c000858909d217b412c808706d63c4c1b3421393aa130408689cb0ac615841938f131b861602100c79f0f962bd441388d2824f25ec4b8898911e6049c46c41ef92a223944a689e512ad076e00a8c2e834f021c2b083fb00b9067e18088fc810f159410985608007000c130825f00d1000e037807105fd0006000801f0a2e000c043849b1f320e2c130825f02a504ae76e82dd12d9021e00f86ab0002007c28b800304a6000400f85170006089c3538087034e07bc5a58221040210f4095828511d504ae09582851e5d04ae4c489350d8a260a043c001003e145c00186a70482089c52881a7033e0c341608b6b1dba2d2c1008609046e076c0dd84f907f2021c1ba856d0f0a2c2c3cf885b06de04ac4a3424180e2275c1d3864c844f000400f851704b2000a100c2cb1279069e000801f0a2e000c353825f04b2294402d8201034e089c1a9819e834f000400f851700061a9c528805b034d089e67682bf1455080635382c1034f06cc0d341d7902a215444786ea834f097c12981a70ac6157423541b3880e18120a9c03b006e124a095c971131224d429d8d2a81b70c6c7f9401f81b6000c27d801f00021ab409581530b2605fe541899282a706cc2cc804502a610540bf849f174e1f743b987d714421f6459a8f650dae135c7b98533069e05b4715846483672a0c58b815302ff28445d387dd0ee61f5c5108f6509ae2c5431741539246319c4be89491046219444f8937132205fc4b9412b84a2036c817812b0002036c00f86ad02a610cc359415381b63af4000804503ae35f42e98c6d1e02135c0a9412b8002036c0018519003e1ab40d98ebd04020524095420181b63af400080450256075e24f82668367164c19583bb0bbe097424d835b044d036e00f80db0b322c5c00040db84a610ec0eb80db04b2023417c80ef11d623046a488ed03661a545868acc81df0a6409840dba022007c35681d704b23bcc26b80db09f601e43ec87d7161628840778799008e155c47540db8002127c022848b091a344c06d84c7021a2dec0bb80f683af075c12c899283af007c3568001008a09640eb85150a32127c33c82c308f1075e000849f14a2122c246805b1a26036c71984c7021a21020e5c5c711d9021e79f84c680f7135c33e879901de171c474407980f2413434b407996e241aa023c90b0f32237200fc01f066a01e4043801f0002011c001851909f63f2c3ec87db0fba2cbc39f8a630ee6399c731861300fa1eec17b8f611b962b741ba807b082a126c222848e80f7313c29d844110720d3c4fd8201075a14dc0e5807a810f01e422380790002399c52e808681af0f1c1e283fd0499021e00f8e63003e011c03c800309f63f2c3ed8a63082a1f743b98613088214dc50d81731145007e03c84470002127c03c8047000613ec04380d70cf2399c1328fcb0fae1e3c3ec8b0b165e401430987bb00fa0bdc7b08a531b9614ec01982411cfe17044f4830506ae27e46ae81d7003e2fca120c255048101f66bc807d127909067b08a530a76107206bc9c91379021e0a48079088e0004043859f1505021e03c8047000613ec7e584150fb6298c02280870002127c18b851901ae1ad433c855d04aa0ec45d585b309ea) (ReplayFast.packedGroup 6 0x36343948051812a099c34840319bea19142bb8e210e51002616e80090a2e00c412d866a8063002428b82dd04b23722004c2dd00a21fa4004825104b6128433c80ef0a361474350869d02663fcc018812706b23f9a093c25d17b500c60188359077a01ac05880f68063012c23740098d561a9c2ff8edd05ba0144250867900ee11bc077851b0a3a1a8425b8ff304b200c4165800912f626244c1860b024d00c616e825d00a212841938bda80133b7425086790bfe01dc23784c905421f2c5858b2f04b608642398b4b04ee0b2c058812b1d5e01ac5358a5b065e00c41a1800906ea115c2b68571147a3574032871281df096402740518d4e01440778353135103be02886a7061e26a2028c14f06a60b74028825d04a2096c07782f30d421a7442b883485e71aac16e825d04a2096c077827707520d141b08835103a005c3ba87a90ed20bcc34f844118a22ea439e4291992e1df4474414f80a20c3c16e825b0d4e1aac0a7851b0d3a0e84148884506150a46405830a829f1aac16e805101de0c3c2cf867904b6053c12884e700ae0a44185c25d0bf5053e77f84671a7d03be13b830b0582097c676814e80a30b7412886ab06560d4c077805086a70b7425286790aba11bc23980b104b2013c28d851d0d4212dc1d08ff318120d1e12d806a86571aac353832700a23b744d887cd052e298c46a88c711a22d64469432784a20b72190c51b0a3a003a18ec7cd14c625dc4d188d082573b5c095431b965e28da18bc51b0c8226da187c6ab061312941a342f18016003c01a413382ee04cc6ef414f86a6053a0cac4410eda1e7421b85370a722b44284819485df129433c42e794b226ea16ec99320360b2e2528cd90172295c252899b00ee19e2164c0750336237a15ecc930b79014602888ea857717fc03b42218b1a088215ac63d18990aa61cd8262845b089c1a082628277000409d807682cb16fc2b08edc82ab000400181550a3a0c3c71786a704be0444187851d00de094c260816500b6103a0aac0030d560552110c6310b05055612c826102a9058e00a800d0736191c5e541558006055428b80e70002058c2c880450cee094c755899283d7170455681d1843e268a0b1c25f04c2000c353800302aa145c0e880e70a3600040f58647061a01ac2be8341046e094c022822d0442058a116c2bb098908860868b7b171a03b20f5c00f0071074600181550a3600040e8869d0b050746323806b071a15f20aac26102aa097c00085910b1209840008003037607440078d6b059a2e4c33480170c1218ec3d781e78a7a12420e8c003000201b402686a71af506ee1868dbe82ab097c0aa4163895619e20aac003000200e4096823d1b7e003a096c645072a15f203dc2511a65011e20183728007097c0008003025a16340a986ad09f6094c03d8629188e0dd40aa851904c200e41ef8ca10b6a13242df8259008e256463488f5132211f45c0819a808f011c3ec87d714ee28840b4867d02c5011e0dd8a2114fe011a0ddc75d14fe05a647e819f08f905560f5858280f70004096858d04a61ab4001815500de098401c807b0682328402d82f103e20aa203dc001000604b40aa811102d2146412c86ad0b1a094c0a984fb0afa06ec30484c50792312c15e82b50d261f5c510878f008e058c03d85d882c70a1447941558b1a08b42c6815300260b0a0a9c42d086215f2096c25f00021ad41308221000613ec1298259025a01bc28c811102d201a40f3864f02c61ff42c4859106ea0d0465084c909d237ac15481d102a625240aa898483cf079c51a41638d6a0964110812d000201bc32781c50afd054e2ca82ef0fb21f5c39f8a770f1e058c40081531281058e4a98e9d08f904b6000826100060b0c0b1852b0cee04b20b1c00100060984161904f1e7614ac70f85a5063e058c34c82c50bda0b246f541638002098425c84bd02c60d0c09dc40502750b261eb84c4858714ac70f826283d718fc0f585bd04c20f7c01d42bf92e62ab449b4237846608dc2bf422180060004039822120a5093e1f6897084630b9c4a141ef9262183449741e198ba25ca0d5c113049e2752001c25f0005059617884c0800700040f0858d000618cc113857d098e0e5455f400383c21ab400180010b1a08f40b28309022208c41798253156a131c26082610792132403483410afa286430481ab057a07bc15ac98512e614f415a41ef8d2a07bc17787d90fae112c37784231d050af62c686610ac108c6000858d05920004118823c842f14f4306821685630d3c29e877e84cf10ac2138ae083c3000c0f0807300e23d32127cbd50f8d07860f086b4808f242c74a804684630444118423d84c629144f0857e8463000426383df045b098401c41e18006000412f81e0842f16b43d9869483c3098412c82bf0982131c27581e1209e0d0410b823d047216120f0c2bd0586376403488128007000c13080010b1a0784319857d072a099a0f0c25f0d5a0984000858d03c200e411881bb06820ac42638635021a15fc27c822d080e0ffc3364039807200ec2c04231897e13040888263068200ea0f0c26103c218a42f18667021a285a0ddc6ad00b600042c685810afa18d46b781f10222094c15d415392fe0b2c4b540c3871e376a026c3951359000e000804d01860c5c1188261024a35ec00189f702a5000e00080c30462)) (q (ReplayFast.packedGroup 6 0x5060a88140839b135c58380fb05b1071e5f18026837f222457c419d8f6e1ed45108a7519722be2095c94502470a944644087862e2552002c005010e0024000851709f6048c4a18e9d12a625fc4b6853d0256407c1288821120e2bac45c412b92620d3c13c86a71909021e00480010c8e146c28b8589181e021c2bf81bf185e3c4c1d781c68247048c093c8d3052e23b41288d928247001400480010a2e0554091812b04a2049c0b7c8211325049e128816f129a249c09388ca8333087c568416f9ec217040b788f911862ab422081d082df14f40cc824a8257191c27d816f0b2204ac80d416f8d4e085476e816f033a2ab4474897108823a4c65e419d8da228fc3e6879d00ea07345684199889617040ff416f922e2314093c44103d5048e00480050002145c27d89412022048c043c0090002191c0aa851d0a36145c2c483b1181e049c789822d0ac2021c35381e90366082a091c251127a14f42e08123124a20845084123927224f44218881088223244d1879f0f4a29dc3b986c902462cbc37785510a9e115c1a98192800b00140b7905b0012145c129802682df145c002905b02de254467582510cea1ef43c484ac82df416c0cc854b000a0994004821909f605bc4a0867510aa223c4ba844b0f6a1efc53a8773090232e45558b0707060e04123819c82df06642a58517000a416c1328009043213ec0b789431126216474e89770cea150c3de87b50f7e1e2453a8773140e120465c8aab160e0e0458482478cea1efc3b987b514ea2bdc06880cf134a1bdc39780ad151a0d4c1aa416f800a416c10c84fb0356112c33a87b70f7a1ed43df8a1314c629d43b98a31090232e451c8c0104a20de42a1890301a2091c0b7437983560c1e22587f0848f0e8c33a87bf0ee61ef45318265160e0e9c22586750f6a29d424080cf01a22bdc51c8cb9134a1bb437b8737015a0e1c20d8a8c82df2c1c4968c3d06f205bc2e28bf683570eb482d41998a2e001400484fb169619d43db87bd0f7e28fc53187890ee630040cc894f100e24e44a8895319d6253472386c5160e1af40d58c4f0b820d2421c8659070a091c70d419d84a224120ccc005001219d482d826503321edc225827e833319d43de878914c61edc51f8941128624fc49e85c115ca2b0430589c503322bd432c8d5d0e62091c0ce4005a0b61e0482d800504a23ffa03bc28f120d001682d8517000a01da172c28f11f901de14782e4800b416c1d686750f6a29d427d82510c8e32e41ba851d0a360ef4131807704ae0c1c35c834317560f5c4dc80051396156c14a416f88820de4568816f0a6d0ef62258809206d0ec62c58263071a38b21d6c009051e094447d43a98c16112c2a18aed07020e0c44b881b0eba1e1462c89c513b224221d3c4390c1e30b446843a1818a11fa1c5c4a912850dce0378073047a38ba1abc357098d0dbe0e18a9886c7016402b88310c0e0f7c7e44357884e0d041f9411580b20f5c034811486a70fbc1f58530865f260c29e897086572d7c346432780860f0a18fc25108290c5e14d88e4834306842b1430f9396017434682110ac505be0b789fe8013002429a430b813a346466a8bb085ff1e3432b40518a2e01cc1cc815b1c260142179c63b168e0f7c1cd8d11046619942db42dd844e2d242b081e9034d0b2e5de8988857b1444317828d121501de2ac807685773b74510878f04fa3bdc5ab89e7164909f64c48983110625c2125c28b118d06ae2e08a9282c70134007404b95a22382018c98112de171c4c64009806220a40044031801200c428b849713ea0e941cc8397009602547178f8304fa406a04acd4707c60fcc02c8d868097002428b83a5072e0e6424b825f057606ac3b24031801200c404a863b0576025c28d851d009635ac789831f181e0af204bc63b1c5e056c125839b1a223ac411c87fc8097025415d80090c76146c28e804b02c635ac23a8fb5012e2a9215dc0090c76097c1608261062e199c19082fe824f146c28e82a881630a344354095801202540588589038e0d842338e35013a00e40c682131e261602058c09500121aac64981270cf21a9c15d409580121aac05880950b12021c2b08de30d4e11d430283fb1f690a8615087cd14c62b4c47c828d1155099e1a0857c82c301bc352816107e6131c00a83410ff9080615087cd14c61e4c57a885b13ce233a0fac65715ea330a0adc6450f45053e1248ad106c502c6004825f012a16241298c2e812b02c401884a5012a20b428e8045171a3392058c031132502560188009094a0b2c505874708de3b7402284c9012a056c3528609049e3d541008b2f01621e74510819b1efd02560998ce48063002412d80310c76097412c866707be08343558de30d4e211456440318012096c018858904a2097401c8361185d00c600482590062324c1bd8095024f119c65089b50cee3c4c1314095941619e424e82ba806300240188259012a049c28d851d0cee1a8434e8ff30257070c2bf41278012096c6fa86a70d5617fc042825105da03bc2734031801212940e3803081df07d4782405180a23632058c85b0cae19645618b211132330a04ac25d04a22f6a018c009094a0b2c50586790d4e17fc03b846f105a11cc26484e30162096401884fb1de63ccc3e78773203e025414b8b0f11c1025658788c6806337d401886a50626) (q (ReplayFast.packedGroup 6 0x1aac76e803102aa000433b857502c6011407783c9098e351c1a1810f02ae01a407a82550c3a0a8411740ef9dba0aec3ce82cb040204ac4a940c38a6a00c400280518d4a0c4c038800902c20002018c0090a6a0554000802700621a7c06180511ad5030e01881e30a6a00240008027000a1aac34f80ef0b22160c6bd84210185058e4a38911128605c414340ef801214d4000802703c600146bd816302aa00c418a869f03d22b847ad800b07e607ac6c64085810a03ba0f5c00b022a0f8a0f4c0090a6a05540f18001004e00146bd816300620c547ad839a83573a6c48e891712422ccc48741719dba200c44088431272251c4a08943127a2494288853d0c1e1f343e78a210efa298c3b98195069a05c412140318a6a00240aa8001004e001435286ab0c1219144f68031001600341788591035636320f1c6a70a6907464a08943127a0e2c17f888280a301c41cc805107aa0cb20e6c5870af9071e7018a0d037f096c12e8e1e8377246c48e891703ce243a0dbc9051202220c483418b831607120d4ce2f0c760c4c6b5412b92fe3b74095896c82d324d40f38970815f0e0c0574033806600bc6798846815f141465c4095815e246a047c44102e622aa018c00b006101de0f6830080630b34007800d0cd22e4c3d781e7002d009e0028009004e00040aa8dbf0c8e08d435586a700ee00c41b98e450b7a162433b812507f6181c24684c100ae361a03bc00500de002401380010c8e05546df8239035201cc018837309ee3442018c0730012009c0008647000a36fc11c806f02aa06a404a83f30062164411e404f93123454483403180de36fc18880450b3a264a013c027000a00c418880768063023c35240278062168400286a9004e2554004806f00e601dc66386430c8e013c12e8d8d068e0fd45a48341037d01de7e98031800a06dc35c80050d52071c03b86750062094414f403180e601bc0028b85006201dc663825d1b1a2d241fa860902d2013c00487bd0f1206ec2a1856d06ea06fe506848b01ba0c9c25741bb84a2269a03bc0771ffe06ec1478dd283772e1401881690f7a1e243db878f000a01cc027806f0376400435e8375153a0f245a48a91176506ee3de87890f6e1e3c002806f2002182c35e8375153a0f244418f6082d300c45c2806f00e600140048dbf0c8e08e40d4809507e628342468ec3072212bc0fb85a2815f243c55689168063009c00280af00620a6c0fe403192a219d43de8789006102be6df831105c9023e31c86b8806333ac25640278432001400484b108ee023c018816912f2009c160830d015e26344c08945112e217423b898703a234e469885c30a0a14243e686cb0f261d2c0fc8bb2836f18e40df4169800a06ec004808f036e18e466381688377001418680af036f023c35c40af8c721a92018c009011e11dc0378073000a36fc35c81bb0c8e0c4411c81a91bde02bc4cc8945130225bc4c680310257112c29e81f2815f36fc11c807306e62a64179408f815e00142d0804f036e04ac03780730c86179c2f281e314862f4c047412b801211dc057812b0b42009c4d590390a860c1a0dbc00908ee02bc2d08005004e06dc0e3c643037f331c4cc41b78256002423b80af0b42009c225867504fe1eda0d5c3f51c4d04ae004812a815f00146df80af062226620d4c013007a1612057c3111fa500f61a08d8c800b002427d85170a36147400282cd0642381c4df800b001a00d4225803b007a00041108d11002e1ebc0ce8b93035235d44ee88271ac22cc43e78669068a1dcc2c880ae83531a9c01e419d8b12098a057cc31078500f60028b4f0a36147401e829b010f094464a403d8a3a146c1478bc0800b001401e80870012000435386ab0c860b0428e851b0a2e070c64f857f0b1216441cd825d07be28ec1b18fcf036e082a043c5172032067400484fb0a2e146c28e8219000a0b04321803d00021aac3538087015e399c004800109ae28b43e587cf166a29dc3b98cf5161e14c41a28415086a32ec6ed417d805e2d02057c83b10f224744898feb03520dd465c875d14ee284c510876f02fa02ba0d4c91d181e098c48b8d890b22243c1a782d4833b196c01e41238cee3802043c0091192021c128900e810f002436b403d8012145c043803d000a0b0401381bf0012145c04380050582009c33a800909f6145c10c80050582021c013803d02d209dc09189ab033a1edc5108d4b1fa1067633a8feb054e21e441d87b70f6a1efc0ce8a1314ea1dcc1c18ae718b203ec0d441238012145c00282c10246009a0b4c2930cea1edc510828f12163a5451640af946224744908feb160e33d407d853106a629b40e6820e807b021c002803d04a200241608517038d00f60b483750012145c00282c1004e19d43db8a3f0c8640041478995015e00f44808c990a7616fc2a783451016095431641a9990e2d020b4c00909f6145c00282c1004e19d43da8a75051e05a2043c517000a190c28d808703523f4c1b781c305e615fa0d4c00503560dd435482c10a2e13ec00481a9033a19d20d5c6430a36145c6238bc305e506a60048122810f1ae474f86750356145c0d4828f11fa094404341a9800a1ed453a864309f632e41ba8d11193e08cc6ec85b700ae179c34481a9052907464c0898d128a25544c38d3114420ea20a8c349032634ea002c3510009) (ReplayFast.packedGroup 6 0x184c4d085070cde22520e1c68106461a5a0c8c251132505be13382271a3904865e78990805309440148a0a80bb3c8478180691e923c6a014c029009f12944c9403d91fe0a3445840298d5616340bf816f00ba055401486ad034605445f0803d129a24e4457895911fa208453f89270eaa1f6201ec02900ba05545f086ad02de068c0a88191009e20dc3fb887511f6240448588a711fe208401e88f9149a2b5c1a7852f04560bf42098cf50dd22cd409087cb1a1106462c680291322252445f882100ee33d45d787510eb6311a027ca81132600f63ee87730fae28843ec8a77166a068c01481510b1a2084022848108fa14cc062837502da311c076809f007a013c4a3893d167225020b7c05d02aa00a435681a302a22f840b985330ed6283c0b7895914fe23f20b7c17301d214cc3b58a0f0eda28843b78b3505c21f9c41b87f710ea23ec486890b14662fac39a82db149901760c8816f00b90646666828b033d0176014858d0d5a01744c8894909ae064202ec1c301ce141c52687d90fae29dc510847d06ea311c02e8b1f065e2fcc49041c392ae25347c98939124e2e5c57c41b78a0e29ea0c8c0771246395c52a8a2c82eb143c65c412b98d200140a8405d82563204485403d80ba00f20a8c19102a224e2095c8fb1202241447c890b00ea0d3c79140e798ce086c7de407597a2242a02ec95b12ca171c4af404f95fa118449a834f12e100f64a5819112b624ec4af82b1125100a612a858d038e004c02e80290cf200f46078db90f2a0e5c19e8395038612ac0228561009e05d42fa403d838e19840db4029838e00a41cb81c700520cf401e8a0a80531634014403d8b1a071c095805d09561aac35680130ac200a402285bf0bea198405a82531b720714037852701ce03b40b6803d03462f84299876d0ed628845078ba7132201d4491419182a22da2095c38d0051017635581c70b1a06442f9836100ba158441680bb06e204ac3308497094a11d45f08c0f09920dd41298251174e1f643ee8a770ee6072423e848508a6214a0e4cb15115d00a601481cc838f163412b803883770b3c34141b78b1a158431a833d0b0209440e2417581b205d405a80ec8367140447f41ad8a022c3a0d4c48f0916059c0d441ab892e27cc4fa41a99ba2038c238801309da0db2049c47317b6024c00989f51fd2123a0d2c5d11aa1068e5c189650996251a0b8c3b7008905ae3dc889c82d325246bc82b882c707844e34161844e0f8a0afc16702b71494002852a82af33dc49d412d82a204b422f4151889a112c4a5412d9706132c4b2412b81762a2419a8125808a045605d84a51bc203da00fc01f0b1215945d581a304ae09446fd836706820134087c4bf19420b0a084c5e704d6042421785750ca2344c7e741098b6a16dc1a08f370ace38b43f040ef831e213c2db83fb0b79030e5d38a851f7100de245848f0a3e148404d803713e2190c42740978c8218ec1ce40858e1e159c0d281a31b8a0fe402e40779292394c4b9407180ea1adc3e588d3119e231c02dcb2f1559014607789428063190c66340278b8617240a88ba4801310d44d14005801200140138535000200c431d805b181e01440d4807080a30024000838f00a101c629a805b001200042c480310c7615fc0138d1e80b714d40028009000200c431d8e2f0d56078c0aa802700ee336c6c780710982123402d86770afd01c6004853502aa009c0028001006238bc31d81e30d5601dc66d80710b2215fc260805b80b6049463585b680ef06a41ee89f7180e0ad2038c0090a6a0014000803102aa025a018c0050a6a002400086ab03c60554018858905ba12fc26380710391014600480010b1204b4109805113de09746e14071801214d400081e30062162416e8005097e131c02d81b30212116c02e4051801205540ad8000809f003c1544031801214d40008005006201c402881c703c6002429a8001000a00c403880510c623b7430489af02aa055c004853500020014018807100a218c40f18edd135e182403b8155025606ec02782f501f20d5c2638a0d09160f2406286770576160438f81ad04f501c604281e30a6a1aac0188009000200146bd842100e2030c4108a1109ae278a038c071021e36ac1f9410f871a376a061c5350d56001400481e3084235ec0618085006201c40aa800102be0fcc07c810f00d209543048edd022a093c5a28d1502f5057e30485910d560e341a183bf0792129c15e87cd0f2609f40db828d116e279c459411590421872077c287128d0216061869f0a6a1aac018807103c600240aa8027000a35ec0778115099213046508085026f0d041cd41158012078c0028d7b0c1214d4018807102aa009c0af808507e6131c26083c907ae13e409b816b01b204541288ea4822b0aec3ce8edd04020b2a042c5ff021e0424128825b05da01a41a18115010a01720afc5350062002400080050af60d5c0af828281df030c30481e30a6a1aac76e80310012055400280ef02af13247f584c1194203e41e4804f03a103be00485350d56078c76e80c30c1201dc34f803100e20554000800501de04ac0d5804f01f20d5c26384c107920aec38f83f307ae0bd427c8581026e06b40b580c504f501de1808906809f3b740278edd00ee34540b489828257251c4a1838b00c503be00481e3000a35ec06186090a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x25f201ccecd20ae1f5c3ee878f0ee60f646d7803881f3139402e80070a9a3ed405e868d07f61d1c25286ad0216300c07c811082171ab400387470942129402e867709ca02f4346854d1f6a16fc1e48bcd000a247c12a8251022e039c10284470b66085c0cb40bd800e1d1c252805d0a9a19dc3568689017a15a413784e51f6a300c0888b5f01f32e745b640bd8272084413982ea800f017427286ad06f638d424e8b51094a19dc250810d06d2001c097830e800f00142728e35017a0d8407c837b0d1a272c2af810b04ea001c75f825b088e3df476681b4821b01741bd849d0942139471a86ad1926328418584be817b13941b0836918260c3c0c6810b000d01761298ea900ba094c35683db11dd017612984e5000a017424b84a5021a15346458c030a4e2e742958dbb04c202f457d8057058a097c0f84111817a2bec66a410d80ba128433b84a5092e04a427286ad000a0d1471a810d0222087c64984bf09f6149c0ad835d085a15f482b87dd0ee600e465a81d880bb13942378e35021a087c129811302521834155800504be3d2402e84fb1bd209642df817111820a34474417183020c62094c25309ca001447a817108de38d40868113043e25cc46d8199126e0d640944171800a139422c86ad094a19dc2508a9f117e24dc0b9824112fa097c0b84241800a110412984e50f062a842df85c10f161a344b987731bd60b8c29b836909f6139a0cbc97f130a25444ba892f18563b342838cc9032d087e1b489cb1bd905c61308069022e0cf479082411942061208bc069000a15340b88341022d066612485c1033222620ffce6b03fe132c6c888e683ff087c4b0890703fe27346a7421f86fa23e447f81b3002e2402098c21f0262229210fc29902130a8c46040e3864a0232054c4951715024e0548940810b087c4a4400b8d5a179c1538589010a000404986a70cee038c2f38d130016335c2da40e38916123c0b385230a5210a42da4093810a0a9c35682530d4e19dc08482510916123c12b8bbe810b0a9c2c485e70d5a125c35380e3179a024c41682530109038e2c483610356026c277825b031e038c2dd85b700de137a153ca1d0bce158409e826b1e6e094c65440a9916e257c05488ec8543094412b8e1f1b9d0a7e4ae844d127d0a56494844d124906a6245848f0352059c6e88472807b114c01e4293898a13042148b4d07c50a3e4828d4f12bd012e124804a851b0e4c46f830505f20bea143c8d30b8e233a01dc03b11590a0e3108afe83a307445dc427f91ca2fa4283800511e9093e1ba824e84fb13f4450401180221c3a015c02b0915035e24d859716320e4464e842501ad09ee00a8c6084f3140461142638cee0fc2127c609181d091e2fe86ae82d705ac50d41a78b12069a122c4950031090e2ef86b4847b0d8403442399ece19e20edc2130b02304c78981da846b239c47a88dd11ca238c28784d3163908be2db85bd07f60f82115c4270b7908862c88b16843f132c4b3421b983e3412107c53b089a1bba100c977125a005c4b441ff9262274c4b641fd968622ba0fcc613153503ee07d8531020a10343a44067924a24ec49c81510032019c555412d94ee2cd40a8812d1fb107ce6a08d36838f133c0d7ccd316e9067645f860d116d06160a9826282f31fb44c541718afa322411d40b1899623fa036c25504ae413a035c453016101a6034806d00d6002208bcfb51c7e131206dc1850389032667c8a0519fd02c62878a7919f10226290851f0011021e349822b0d2d018e22084cf00c5020e0bc894280f7045c041813e80770d3c4554039916a25dc532892c806b05c4247402b97b2035a00bcb0f14be274a008c55b0d45003e49585c1125d00365be893c8017179c65540099ede036c006800f001600ec01a80b10cd200246b6859101ae00440028887001a003c00580b10cd212843e484cb094e21ac03d8e0709fa114c3f3802a801300440028887016219a4006800b001e036c00b803b006a1a9c6ba88490072035c2cb879706fe26ec29d8b750efa1f341a28a6300120f0201cc011000a003c006800b109201ec703888709fa114c0588669094e128443587c9035e00ae5a18086802302c4334800d0016003c06d80171c2e00ac6b686130016003400780b10cd200ac0088d6c8057164401c401180f6381c70b8507016219a42b586930fb22cbc0088b0b0055004603d8e0701b60034007800b007600d4337844b08a61f243b384a101ae165c3cb846d00221d1a015c07b1c0e032428380b10d261f643eb8b3514ee12043b1866900f6381c06d800d001e002c01d80350e4e00ac29d85471726165c06b84a7094221ac3e48af70112021e04387c2816301ec703800d0016003c06d8017016235b40ce81c71c2d0676006800b001e036c00b80b11ada110403d8e07000a221c27e8d0514ee1dbc29888490db902c6006800b001e1dd4151800d001e002c05887c910d6356403d800f001a002c01a8df681630034005800f01b6005c01d819d0f2e110403d8e070a5e1d9c0028e170a0e3434053869280f701ec5e081f3093e02c203dc1f3093e01ec43541f3801a3c5206dc2e70d56096406d41ed88e6100c5a841eb8b8a09120a6c14d0d25009624b8115017200920f4cc0f1b9a16020f1c50709fa243400288fe83a330943ee41cd920624343098876838f) (ReplayFast.packedGroup 6 0x19e4008801b093e04c200dc061007a00dc00880950bce177c2df801b04be012a00dc06d0346027436b90191eca28c416487cb0f9a1f3c39f80bb14c61dcc20a8b0f173611ec2208ae915a20eac00d803280c3129c4c9803d802200f42cb825b185e0d6c12e8068807b00f42f38095006e13c4008870f012e127c12c825d05da018204bc03d006e004404a85e70bbe16fc12d804b80da012c05e8956809701b425581a3012e012c347812b09fa2dd43e58b3514ee3f6471883450e15025e4bd8947017e259201ec5e7012a00dc0d180110bbe16fc01e809700da052404d897b128e25944ab80bf84fa03fa04dc06d013602f64a588cb124e2dd405bc2490145026e03680450346026c025c8cd11ce012c49440a38f822b4204dc4fd16ea1f2c53b812d19ee027c06280f2812f0044098407b82e622f201ec5e7012a00dc27880110e1e096412d82ed04ba00f4617859701f20186060807b00de0c4c070841e807b156433c4037807a00dc008825b04ba01a41b0870a807b00dc387825b105a097411e40378fd2025438785e9007a125c41681ab06c2026c2778037031e028c04b85bc8097110403089a2807b177c2f3870f012a004401e84a5016e011402580f6817729dc67b80a7919a013e14588fe8097177c2f3870f012a004401e84a5016e377a01ec5bf1be23d9401e803909fa0a2c466403d944e00f4027875d0ec2288453189b100962302027c5551fb6120455580cb1155004612a825700d20944387801101760d8402784728023025438785e70bbe16fc0c8806d02920114053801104a2406412881a30dae027402280b509e202f405f816d14623d94019c67d0f96288439f8a77082a2e6c0198194817f3f7409f40bd84a2027405a81a3058e04d41368f650cfe03b42b287cb018a0d1453b8e3102ad004638780b5002204d413140a78e1e02d424f8a8301ee04d4008409d83462cd43e5867d1ec902562f380050485020629984c9150d0096022802502b101de174808080db399c46a82512039005600a839703d1016e24f81bf13390166265834f0de1011e05c80548073078c47e401f81ce0e7a009c003000a1ad2003c2550541000e001801f1325000e00182510179000e00f801309d213ac2f686ad000e000400280030b1217f42b081a10086011c0a980390476035c19e8448808f0014023833d077208ea023c16100d2027426340398a4e054c004835d047615fc19e8f710389007e00985ed003e1ab4003800104aa02fc002825700da01640238039093e387c24584b7068500e635680070002004c2f6801f00b2094400280bf0006016c01c816880b316241234039800a039c05384b10072112c03b809500b225b201cc927129a00e44a8401f802602fc27585ed09921ab40038001000a000c00f810d01ca16242fe856108920cf411d81530771039602d810f01ca30ac7d58d6712a1043e49c838b1222141c0e840e580b6039448e896d1cd23a745dc853d17e10396072892b122e39bc085c44103a10396306853d03ce0b7a01cce4912a5007e05f86ad000e001400180e7019a029c7964013802602fc022801f04a2007c003800104b60014001825d01ca00e425f8153021d00e6356810b0071039600f80070002096c12e8069002602fc0868005000604ec02686771d56057c26081f701c9043624f80f981ba094402281bc803f004c0038001003e03e42c48a8281f30014003800300261ab405f8e7f1cce02560868095001a03e4488410d81ce1de451f8a0f0f3a058c2e0880f181a236a04ac0e7012a0afc086860d155a044202cc0e7022e14f45f8805880ef21544478815123625ac4828941125e30ac7d589510a0e06dc1a787d90fae2fcc0e88377166a29dc39184d909aa11842408c870081016e4c2812b00ee262a00fc005002602fc35680070002000c073801f00b6162405380cd04f6373c12b8e2d06820e5408740a792362474462890f0c1a029c407405b81ce016c48d891d122e0c14462405b80b625b40f081111255016e0b480e7022e016408681130fb2016c469411792fe241c7348e9d0a7a2fca089c3051b25007e0028013017e001c3568985131604ac00f807792e601dc71d401f800a000c79680010b12007c13d8f371b9e12fc2168f12817f001c410800080b3203c7d54013800e1ab400080bf00b20014009806c822305ac467410d925624bc18288c680b30014003800300b21ab43ab410b87f60caa02cc0bf000e0004002800304ba095c04e84c509820a4c6258059034d03e64a18949071623ec1188b2a817f001c05f80050006082c003800101f2162405f810b02a612fa085c6ad000e000405f80f90216005402180590b1209340868b19031227ba086c0bf097e02fc650815a821716240348ca1097e06140a9839702b503e6002800700061ab43ab86ad01f201645b189b881f302fc00380050006082a05fc6ad000a001c00080f900720f5c05f868d000601b45af40f9817e1ab400380010b12001405e89b907ae01b205fc6ad000e000400283fb007216243018b63017e02f63568007000a000c3ab40398072099c0b0405d872e15f201cc42b0c9e33f4037822c800f1ab4002845909ca01740038747179a1534252867709423ed41e480bd0d1a16fc07c89cb0bfa02ec27384fb0a4e0d740b78039130a262c54f89370f06)) (q (ReplayFast.packedGroup 6 0x173c652895a80bf035402f8a2105a202da06fc0df01ab017c06a40b78cf602da06fc0df14420b4433d82650d02068c252813081c732944b040df9b222884168805f00b21a04264867b000a068c63e8f5881af0d646ab847281ab001402c40bd887213fc29840bb9942056c25f40b782421a044c840838106052409840a38fb22cd45188bfe810b07f4472408384a208fa016c13d0bce1b642b081cf06ca0d6c0398187005901ee03d8de680ff00a4015407b86361f2a032c155000202f40014059888e236c14b83ce809702e407f403d892e0e94247816701f100b62db85bb08560f82013c45d068a0452009c013005a20840134013932600b401380130c12035c2be4033924e255c49c8b331299009e02c86a70026011c01e803302560164002806d0346009c025894112be260c4a88b33003203544b5404b8346012c46488cb119a23641228d3080971104124806512ae259402580190eda1dc43958a63096616a44d140658b86028a013c92f107e21f44928927118e24a449a86110c1e2cc427e85c31a6206bc3e587c50f9e0f341e58b2f166a1c943b98ae7096a2c1c03d808b0dd2009c200403d80260bbc01e8dd480c30a8c463403d8026016435382ef000a011c036844100c222dc45188af116222f401e85c310de1dc2030c06d0882001402381730546234c46588cd09fa14dc3b68a21000a23345bf86a711b10166019801300b2236c1778d0080b300cc49b804712b201b4220802d0c12252435a800312ce2f8404280190a5e1dbc4b98a771976303a023c0130cf200b40098609093e01740238f5901c5011e0168013007f182402e9016805b01b4019812f005a1a9c08b402d805a00cc036812f0c1600140098047116e2a0c1778679007e129c497404781d201b43058ffc805b01b4019812f000a01844ba895d0b86011c45a802d02e6253c27e85330eda28840dd80591232094c51e404780da25d42e18033025e00144ae806100262a0c1778679129e349c25384fd0f9e348c023402d80da182c45a806d0c162344019812f000a25743078611002619e424d802d008d01865dd84cf0c16257202cc79920922eea019c06d0c961834347803300260bbc00180590c1a3b34304823100c2132c0328951104207bc61580190a5e1dbc62e8a77181e0dd45c440658462000c02c8ecd00c2132c280860d00b608841478ce303dd0186306868f00670d7c0ce4013806601840198ecd11a6004c2c8868f008a3ff402a829718e501664b0860d12bd004e01982310d1e01640098c7280c3183403640138026094c04e80331d9a1644001806d0c1a257c2808c2b0996074202cc0331d9a16242c8823100da1834469868f053a22dc13280130006016402d81fe80b301b401982310d1e3b342c481e10b22004c001860d12be25444978c2b0a5d011e06f8930806700cc3538012807f182c041895f01762542019c985131604bc2c481e10a7a17042c8893711b60114009800312ce01644a4833500aa066447a4013802600ca016c03f0882133c41387cb0f9e1cfc3b983ab18a200b400c8b0f00fe0cc408f83888067011c2c48edd00ca00cc4bf898312d624bc46980b712bd00ce02385891dba01940368061024a236446688c71182133c5ba87cd0f9e298c3b98aff0032228c465805b050a00ca092c125024e0854267895b0332239a092c249024a049e4b88935033223ca092c2150147028c4134061808e1624032804500c2236446688c7119e133c29e8d5f1bce23243e780550ee62bfc45140619dba0114030896512e20cbc49a8059128e01544d4411f8a06280a030c061054622cc45888ab016f02dc6f34061808a015469387cd14c609440a7404780ca3b3408b806d01be04a4022812f000a1104092897511a225742e1860f0c22133c124828300c2047c02388b4824b182c0934047894a0494023412f84d225f208fc95d099e170c14f893f1a4e1f2c3e687cf16622cd4531877306962bf40f58b0f0a72140c08f8bf6825301942cf40df925a182c497406580da165c76e8591022e3b3406f898512d625d4469800512be379c3e58b2f00ca23b41288e7e81bf165c2c881171d9a182c4be896911a200144ae8de70f962cbc4c780df1479045e4bd89890c16260a00ac589002904562c4856082270334088d017000e0f7c1cb813b0685043e01486b481ff11cc1b0901681f337446c5836d08e5024630b809081ef30840ed40e5808a015203ac67b00e9038635580cc81b300040148155103101d606c88d905160a5c15b807481b30a1c145829700ea094406c40558172129408a805481b3072c47440d581aa1db206bc38d1eb1032e4108024818f20a425280b9008a03cc08a86d301b205da060c50d03b902fe22089ff018e197c30d86e9034902f62c4826a8177132c13e40b383f2028610787d8813b23146fc8e0c81371b64050402b8936010c2c88391005502662a485ae8083059c708402f805e010204bca31175901a6059806880a324fc488808300a101ee2658098806301cc037815b0061012e4b284fd12ad00f627e8441003214dc267807a806f239c02f891480371a4c5dc8f268023177c2f386b5007a179c04a80370022177c2df801b034639d40368597009501864758c29063a066a025c04b0f9a298c1be80328097066c5ba88e68067230c60588f88037) (q (ReplayFast.packedGroup 6 0x9e12880370cee002404d8005009e113426b80ab0f96024c59a8026815709647dc4093889a11643e58b351afa1eac049409b806e129c04d80ab04a20b5c47040ab806a00dc253809b124e24b4074815d04ee0024002804f089a135c22c867b01562e2c2f087cb0f9a1f1459a8a77025a1c9422e8c59015e321c25983e70666051406981690df61cbc090821d06a902ae0538008813700d40ae8009000a013c04d80aa8153135c0548b0e815b0024002804f0157135c3558b8b03f601b2053c6ab00d900de01b809b84b209446474037803e19ec004803502ba001402784d708b22e2c3e587cf0ee601b458780370fca04b42f0809f162a05b41f888aa806f00dc04d8251192d026e0048005009e11343f18b8a806f0024002804f006a057422684d7003e2e2c3e28725096a12cc3e787730f9629dc59a806d161e1b9c06a8cb914620cfc63f833b0a5900d601a8036812b36045ba403588b20434541849f01ba082401a80f2811b01cc01b4087802231240c2403784a204c2013c45d0022346a00fc6ab0011005622687cb0f8a1f3c59a87250ee6117c25a8b15160e022c05640098012135c02c8015009e14046d38124802b2abc22c80d880131164013803702aa0274000800900520332004c459011a026c013803700f20554000858900b2135c33d80130012059400f400988b2009c01b8155013a033402c80870a16057427d8459011a026c013803700f2004c00085890cf60b740aa809d04f600540f4836b08920e641f284c31f82002410c809502f226cc3fb88f9120a3e540538c3a812b1434285813d09ae1f643eb8b3514421bcc33e8681076604a410381d6810f1164046809b004e00dc03c815500b2135c8158bb480f300040aa8094804f026c26b844d004e01e42c48d4480f3135c02c80270fae288433e8501089a1cac25983e90d02081c25a811d0fba1dcc3ec8b0b0136152c03c808700420ccc024873106aa2c3c61b897715b6049a043c0270fb22cd436f4079804e1f6459a87d7089a026c26b845d0b26135c5108cde804f0164280844d0136135c055802708ba0d1404383bb00f1021e2088058804f023404d80ab089a135c04385bf004d021e02c8501010e1a4c34b844d09ae2dd40e387cb0f8a1f3c20c87250ee612d40a5814f0e02030c5d1845f0116046c08240c38ad60164280844d11f22c3c0b185ab0ddd02ae02c8501089a135c3a88b350e4a1f2c33e8681040e12d408e85bf09660fa41e486970d26021c0a586090b5210642da81d6814b23e44e989008137023433d8459015600dc00080a501362404142810f11d10296000867b11f20a1408788e08137135c02c808d015600dc05287cf0ee61f1439087cb166a11640aa80e7013a026c1a78a2515160c0c22e846508a20b3c15782ad023608940838701029d02ae04d805909ae140483a80ab13a6284c59a876d0f96070c29940ab9a9e23e204dc4d70fae2884052809b009d029622c86810002055464780291835026e26b80590fae288409985a70d0219f410387dd0ee61cac2268501096612d41f4811d014a369c04d809c814b24ac4068b0f0155026e26b87d714421a043ec8b3513a60b5c12988e0811b016426b84590136000402785011b4e027455781df014a02341298d84814b264c55785991505026e0418591162e16441d1867b02ba1ad42b5805908b2135c0148a5b1602030c2258155009e05340ba837514e6311c03a8133038e08d40f987cb014a06c45f7408d84ca016426b8799053202343e28a49115d025604a809b1e6e04520a6c75d14ee284c3ec814d08bd06563b7876b14ee283c5c4824f1535062e119818a8327236477482511de506261fc85b4830f0ed402f879d03e901be03786a48137025404d415d82ba0a5c13f8251051600e20c2c0110ac50576465815b8a0e13f402c8005009f233414b804f11cd029e3ce879b1442283c0ae8303027900de053805904a2096401b404f84a2013a039c149008a038c086406f80e601bc0ad404b894a012a0c0c0b901c905f631d8bc482ef01cc68f821282e31b642b3413380ea19f2094c67d076617342e58134812f1f6459a80970265035606a894e815702ac2ee40a38252028a048c1290156024205fc129015602fa0b7c0ab0349053609480ab0299014e09480ab00a505a6055817c805f02ac017416782522ff207ec129015603f2011c1290045058e09480ab0c4d058609480ab17f5057e09480ab0325057605587de82b304a435f415782521b0a0a7c1290156269209fc12901561bb209ec0ab02521ba2024c0ab009104e605586e0826b02ac55d413382522ffa097c12901562aa2095c5bd085208ba05cd017094602e206fd017017302e406f4129825220cc14b882e825320bc128828b106d049e05584cf16ea1a0425984b5040e0fa408e85dc824b096404e412186661cbc3a283550b8e0f4208fc4cb127103fe07f8032822f159419e89ee81ff11f43ae8a7714421dbc58789291bce24aa07cc089180902ae055886c81c7129424c8cb702ba04ca055c29710e209441458874805b04f405582470bce158436c802d07ee3cdc2fb89b8815702ac45d40df86b211ca020c3970b0a122c020848e80bf017c61c40d58a76253205bcd5b0389017e0028a2105a21a0402f829b12c5017e02f80d501be28846b186ab01c6) (ReplayFast.packedGroup 6 0x56c031809d0d4e0164128802701ce2ee45f9806b01921f5c3ee833906ea031453980cf01a21c8c3b9804d02da048c017823b08160ca4040843f099a1a12040cb65055a060c0ab80fd03a604fa017c02d009e1a9c02c806304a2039c06480c502b602745dc87dd0ee601ac1ba8255005d013629b8533099612a2017c821008a373c33b80f301ea02d4137816d010100b6128800500521ad40ad800500b2018c04e8bb90fba1dcc3ec8a77013600b40018477104200a412a901707be00bc23b8dcf02ee0dd405d8cb909923e42017c00307be04ec405804d0aea02ec10685ec805b026c002802900b2056c23b8063013a09445dc802d0fb229dc2f8402d8fba1dcc3eb87230fb229dc59a809b000a0164258815b00c602740138a11001228c42258c5919062cfc583819317e6033c017800311661624016409b8322026606380ca8083125c0209016812b1ab4043849b0471024e0318818811f021c098807306120432043c6ad03260024043808b91920a5c14588e30113094401340878112094435580868113018c070809c810f018c04e8993004a033203ac06d00c6027402f8e051b7a170c03a40658012019203ac96b009622da01ec28b004d00e624b803908e60db419e803c80df14c4047853280cb1a9c0c9406384a6096402ec37d004d014e3538058809311bc4258407031100e624b81ec80331f3c3b98019124a20841114035806a132c0e440378ede1dac53b8a0f17122de4349401792a6253449c811f002e249a01ac4cb15361f643ee8b3514ee1dcc5798345006d00ce31d8eb1031e08ac077402f8a7e00ba013c99302f6009c25280df0049009e013890111f6002448586ad120e1a9c0198903000223fc05081cc806723ec004890b0d4e243401386ad120e208447c8441006623fc05881b30a62297c052403391f6002441088f912161a9c01389010d5a241c0aa800311ee044c48688fb08821fdc01c88fd033e0acc11481d10fb61f7426a84d914c61dcc06080be804f23ec004890b029223e4353890d004e162454188fd00ca002448586ad120e23fc05881950031009e48688fb0012242c35689071206000405881b3184500860a4804b000224b449f895d0012132c280897b04a61ab448c810b12ed007e00f8033004d007e010893f12f6002400f403384a63c5a013c021127e009c4ae84cb0a0226ac4bc86ad029225dc7c6892c804f0084000801e8043012c00fc8d1054a25e200ac93f00121922008c227026d002600f806d00ba0024024801509f6007c01a8033004e1164008859f02fd00460088253010e405c3ac8d13067a05c2004c0271cfe007c00980490066009c0048005009e170c69887cd14c6390c01080631259008669887cb161601246968288803b008400e8462809300d400a84fb1c9a017200ac03504a60052023ca6b0ffd005604e805d003e00d41328009000a013c22684d700de2c3c29880bd087e01d43e587cd0f8a2cd43c987250de6117425984b509a20ccc08181010092173c02980470b4e0f4400a874a80a7113426b87c50e4a12d408184b30f962cd422e833309a21bcc0448053026a15043a1816107a1022622684d70f8a1c9425987cb166a117419986f305a600543a583d1025e379200ac4d70df20052024c33306aa059c39687310e8604f402483d10c2207542eb809880eb027400480051b66013a037c44d0ede1db459a8a210e56117433e8511183612cc1a285bf079205c202ec05d004e264a02ec075001200140278027003e057402e844d09ae129c0a48c1b20321f2c3e78b3514ee1dcc03740758012001402780270066007c0ae805d00da027480c8141125a0b3c054407191f224b44638619125d01be67b845f0a66031404f816d01e101761298034806f14c40e4843515de32e201ac035004e21ca01ac0271b2100ce01389931042002405386530126009c0048005009e135c0198589006e38bc04584fb0f961f3c59a8773014a2c3c12540338012024c0138005006618ec717857d0afe054c01a805d011208dc095403580de02da019c093006a2a0c013800908b201bc0198c0f156e036c08b40358012194c01384d708b2191c01a816d00e2057401985330eda03dc129902680e3002424f80f8806b2a0c00486470c8a01143298027000a013c22684d708b219ec0ae803301ee09546e783751e26045c0b2867d04e21f2c076901914ee0e82019c45902ba194c0098009000a013c22684d70cf601d404a803300e200d2049c8210125025622c867b01fd024e04980090d3e15fc013818d1c51024e00486ab004e001402784d70b12022c3e58b35014a0a2c20a89d3119d022e26b8c1b04a6025201bc589002604cc3e08589006d00d60048005009e113426b84591a4e071c3e587cd0f8a1f3c19b8b3514c61c943b9845f08ba07d425a8b0701160f9c00985a701f5009e013803500b6057412882591042323c0568214806f01d40fa4035804e002401a82810012009c0e0803584a2135c0558009014e135c3e7877302ba072429884350a6600243e5802708820014027844d166a11741a28a7701d632e445583751bb5009e13b8009000a013c22684d7006a057404d86ab004e00dc3e587cd0f8a1f3c59a8a770e4a1dcc22f84b50a66072403680bd0116050c0758c5902d222d445985cf043900de26b82510155)))) (q (q (ReplayFast.packedGroup 5 0x1c036801b052a0944038401b8006167c00c8001009e01b400d86a704f2016200dc191000600540108058803303940c840178012018c04e8a2d0f9e1dcc456817302ba14ca003c1910302001c35381930012219a005c93f17ce019a003c063013a01640038149009601e402785010016001c001805900960524031809d0d5a01b400b893f0c2600ba00bc063000601640038149009601e4356806d009e140400d87dd0ee6132c587831e801f013c0a8800e8017002c0c9400f80b21404031806d0036005c3ec8a771fb22cb426580b30401001e12880068017068c6d340078016018c04e80590006001c0c9815d174e1f5c51086b503be009400081a31459001e03180e7004e000c005809d00b21ab40c0806d0bd600043ec87dd009e05445f08b350ee62fcc00380d509962c3c0648ae70a661054062809f02da129c078400b80c601640018a83093e094404a86b500da167c0c08001009e14045d387d70e56003c23480070996113425983c903ca16d421889da800f01f449f400380521ab400c80070c12004c01f80030b12016c0058dd9001f015c05a80768017062c70c9016800700a435380290032001c30486ad0026292c005802b003a000c0278063013a01642808223099601bc3b58a0f17460222003c019001e1624003402f8046250a015c4970d5a00ac12a8251007206a41cb8068801f003c00ec0290d5a01b2001c1110005003e00c802900c6027401a802f1042016c353802700b226cc3ec87d70fb61f7459a872b14c61dcc0fa800f0222013c01184cb0039008e492816b11910076280844d161e22445f9801d09a224ac081802302dd003e001800d001e013c26581ac805f006401486ad005600ec017402d805a1e84037402f8006013c031809d0d4e00bc02c403b803200a4356802b006a018c04e8111009e1a9c02c85010446132c56f806e806b006401486ad092e02640158035008209440d48579000d00d6031809d00521a9c02c80190d5a02640158003009e00be280802d0f36283c553402d83ea003c220865d164217047fe401984a2006401e88ca805309440148045032600244c980550dad00a6410807f0326002400c882912710066031809d013600b4027802f0326068c004802912860064516402f88ee026c01780350b1219e404184aa806b1ab4036809b005e088c01d8591005e01340218034809b00b402784cb005e056c4598b15006e014a01ac02d009e11dc04d802f02a2014c265859102b611dc0a68037006a2de423e403b88ee026c017802d009e056c11184cb00de1dbc59a8e311dce00ec1a78060805f026c23b88210d5a01b40168151009e) (ReplayFast.packedGroup 4 0x3a940428b4305ee00dc3f5869700d6348405e80968037003400188e300270024009401980c60274002804f0d4e32fc0c9400d8006003400782ef000e001402786a71d5e064c0ae8003001601b452d84cf00c6027451687c50e4a1f3453187cb165e114c10d84d1096a12cc02381010206006437785450a8e055c0ac809102322fd409c4019899e000c46088e10b2e23a4148807b07ce0ccc0af4013832600463538006801b001c0068821001f000c098400d801a16240028063001e00c431d803302fa1a9c33b8c930091003e353800b0026018c04e8003032601b476e8186801b0bbc353800d000a018c018863b006615f4008817c801b002c0098005009e000c031809d032601b40ae84cf005a01bc2a5876d00ea017c084400b8d56001e04980038322000c0ef80868007064400580b90322000c0058149000e2d2c031809d0002013c0068009089a064c35380590a022fcc044400d80060004027819100160524003801300da018c04e8051001a232435380590a02080a005c007002601b40018063013a0064000804f0016132c0d186a700460162005c003003200040038013032201b4031809d00362a0c00581510012064c3538059001e2f84349801f03a21f5c3a78c2a80370064003800300c6006c0c9800900a1006e00180190002)) (q (ReplayFast.packedGroup 3 0x241778073001a167a004c0031af9001e000805b001d00160458003002215ac00380630326002c00084971d8a001402784cf001200347738ea50a761df41a2882d01ae3d62006c00105de038c1db814680130004001808e800f0234000c003001a404400680070006018c04e8001002a0332000c0010006296a000c009032600340038001009e002c0368063013a006c0ad805309962ee405980a2800f0034009893902b6001c005838b0036006400d806318720272003c017009e00140034017803600344108017099606e200bc00d1042088c410800d002e064c258815100c602742c8801b0016000c353805917c2) (q (ReplayFast.packedGroup 1 0xa000c005052e000446b4005800223c2001c9991fa60006001805d0006018c04e80cd00ca00040018005000e24fc02d8130800f0014000800b000e) (ReplayFast.packedGroup 0 0x6205c000400384a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2011105 : (runProg 6 (evenMask 217) (s2011105,get4 s2011105 0) p2011105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h84 h105 h113 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2011105 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3916,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),(R u70 Z1947 70),Z2801⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3993,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1365,(R (R Z2193 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z596,Z4070,Z596,Z596⟩,Z1549,(R u48 Z2385 48),Z3443⟩,⟨⟨(R u1 Z804 1),Z4159,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1760,(R (R Z2644 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3936,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R u71 Z1988 71),Z2820⟩,⟨⟨Z425,Z4014,Z425,Z425⟩,(R u28 Z1391 28),Z2263,(R u128 Z3247 128)⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1589 32),Z2427,Z3589⟩,⟨Z878,Z1797,(R Z2697 u84 84),Z3829⟩⟩,⟨⟨⟨Z162,Z3956,Z162,Z162⟩,Z1163,(R u48 Z2028 48),Z2846⟩,⟨⟨Z471,(R Z4032 u84 84),Z471,Z471⟩,Z1468,(R (R Z2325 u105 105) u125 125),Z3320⟩,⟨⟨Z686,Z4118,Z686,Z686⟩,(R u65 Z1679 65),(R u57 Z2497 57),Z3656⟩,⟨Z939,Z1847,Z2754,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3975,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u89 Z1261 89) 121),(R (R Z2141 u44 44) u58 58),(R u128 Z2887 128)⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,Z1514,Z2348,Z3375⟩,⟨⟨(R u71 Z726 71),Z4136,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1727,(R (R Z2588 u113 113) u122 122),Z3721⟩,⟨Z1032,(R Z1900 u69 69),Z2781,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1089 70),Z1952,Z2806⟩,⟨⟨(R u1 Z370 1),Z4002,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u28 Z1378 28),Z2214,(R u128 Z3199 128)⟩,⟨⟨Z610,Z4074,Z610,Z610⟩,Z1572,(R u48 Z2389 48),Z3465⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4163,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1772,Z2675,Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3942,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2833⟩,⟨⟨Z437,Z4018,Z437,Z437⟩,(R u28 Z1395 28),(R Z2270 u112 112),(R u128 Z3292 128)⟩,⟨⟨Z656,Z4104,Z656,Z656⟩,(R u32 (R u28 Z1599 28) 32),(R Z2432 u112 112),Z3619⟩,⟨(R Z894 u84 84),(R (R Z1823 u44 44) u52 52),Z2703,Z3835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3960,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1181 32),(R Z2063 u112 112),Z2853⟩,⟨⟨Z481,(R Z4037 u84 84),Z481,Z481⟩,(R u32 Z1482 32),Z2329,Z3327⟩,⟨⟨(R u7 Z697 7),Z4122,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1701,(R u57 Z2506 57),Z3666⟩,⟨(R Z948 u84 84),Z1852,Z2759,Z3875⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3979,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1286,Z2156,(R u128 Z2902 128)⟩,⟨⟨Z527,Z4056,Z527,Z527⟩,Z1526,Z2363,Z3382⟩,⟨⟨(R u71 Z732 71),Z4147,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1736,(R Z2593 u122 122),Z3756⟩,⟨Z1043,(R u6 Z1915 6),Z2785,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R u7 Z1967 7),Z2810⟩,⟨⟨(R Z391 u25 25),Z4006,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u28 Z1383 28),(R Z2221 u123 123),Z3231⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1578,Z2399,Z3496⟩,⟨⟨Z845,Z4167,Z845,Z845⟩,Z1780,Z2681,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3946 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1146 71),(R u71 Z2004 71),Z2837⟩,⟨⟨Z451,Z4023,Z451,Z451⟩,(R (R Z1453 u25 25) u61 61),Z2276,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u70 Z668 70),Z4109,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u1 Z1644 1),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3641⟩,⟨Z905,Z1828,Z2723,Z3841⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3967,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u89 Z1246 89) 121),(R u57 Z2074 57),Z2857⟩,⟨⟨Z493,(R Z4042 u84 84),Z493,Z493⟩,Z1488,(R u48 Z2333 48),Z3335⟩,⟨⟨(R u7 Z704 7),Z4127,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1710,(R (R Z2563 u52 52) u58 58),Z3707⟩,⟨Z1004,(R Z1875 u5 5),Z2765,Z3879⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3983,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u89 Z1303 89),(R (R Z2166 u105 105) u122 122),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z576 u92 92),Z4060,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1533 u96 96),(R Z2376 u112 112),Z3388⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4151,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1744,(R (R Z2618 u52 52) u59 59),Z3761⟩,⟨(R Z1053 u69 69),(R u6 Z1924 6),Z2790,(R Z3906 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3932,Z35,Z35⟩,Z1110,(R u7 Z1974 7),Z2814⟩,⟨⟨(R u65 Z405 65),Z4010,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 (R u28 Z1387 28) 32),Z2253,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,(R Z1583 u96 96),Z2421,Z3519⟩,⟨Z860,Z1789,Z2690,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1153 71),(R u48 Z2019 48),Z2841⟩,⟨⟨Z463,Z4028,Z463,Z463⟩,(R u89 Z1459 89),Z2306,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨(R u70 Z676 70),Z4113,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1656 1),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3651⟩,⟨Z919,Z1837,(R Z2750 u125 125),Z3860⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3971,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 (R u89 Z1255 89) 121),Z2117,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z506,(R Z4046 u84 84),Z506,Z506⟩,(R u32 Z1496 32),(R u48 Z2342 48),Z3351⟩,⟨⟨(R u71 Z717 71),Z4131,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1721,Z2579,Z3713⟩,⟨Z1019,Z1886,Z2770,Z3883⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1330 28),Z2181,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z580,Z4065,Z580,Z580⟩,(R u32 Z1541 32),(R Z2381 u112 112),Z3420⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4155,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1751,Z2630,Z3775⟩,⟨(R u6 Z1060 6),(R u70 Z1940 70),Z2794,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R u70 Z1949 70),Z2802⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3994,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1373 u92 92) u123 123),(R (R Z2194 u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,Z1550,(R u48 Z2386 48),Z3445⟩,⟨⟨(R u1 Z811 1),Z4160,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1763,(R Z2645 u123 123),Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3937,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2823⟩,⟨⟨Z428,(R Z4015 u84 84),Z428,Z428⟩,(R u32 (R u28 Z1392 28) 32),Z2264,Z3257⟩,⟨⟨(R u6 Z648 6),Z4089,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1590 32),(R Z2429 u112 112),Z3591⟩,⟨Z880,Z1799,(R Z2698 u84 84),Z3830⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3957,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 Z1172 32),Z2034,Z2847⟩,⟨⟨Z472,(R Z4033 u84 84),Z472,Z472⟩,(R u89 Z1471 89),(R Z2326 u125 125),Z3321⟩,⟨⟨(R u7 Z688 7),Z4119,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57),Z3661⟩,⟨Z942,Z1848,Z2755,Z3868⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3976,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u89 Z1263 89),(R Z2142 u58 58),(R u128 Z2890 128)⟩,⟨⟨Z521,Z4052,Z521,Z521⟩,Z1516,Z2360,Z3376⟩,⟨⟨(R u71 Z727 71),Z4137,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1730,(R (R Z2589 u113 113) u122 122),Z3722⟩,⟨Z1034,(R Z1901 u69 69),Z2782,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),Z1958,Z2807⟩,⟨⟨(R u1 Z373 1),Z4003,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u28 Z1380 28) 32),(R (R Z2217 u105 105) u123 123),(R u128 Z3200 128)⟩,⟨⟨Z613,Z4075,Z613,Z613⟩,Z1573,(R u48 Z2390 48),Z3488⟩,⟨⟨(R u65 Z830 65),Z4164,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1774,Z2676,Z3791⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2834⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,Z1428,(R Z2271 u112 112),(R u128 Z3295 128)⟩,⟨⟨(R u70 Z661 70),Z4106,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u28 Z1604 28) 32),(R Z2433 u112 112),Z3620⟩,⟨(R Z895 u84 84),(R (R Z1824 u44 44) u52 52),Z2712,Z3837⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3962,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1193,(R u57 Z2067 57),Z2854⟩,⟨⟨Z484,(R Z4038 u84 84),Z484,Z484⟩,(R u32 Z1483 32),(R u48 Z2330 48),Z3328⟩,⟨⟨(R u7 Z700 7),Z4123,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1704,Z2541,Z3670⟩,⟨Z952,Z1860,Z2761,Z3876⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3980,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1294 u25 25) u58 58),Z2158,(R u128 Z2903 128)⟩,⟨⟨Z528,Z4057,Z528,Z528⟩,(R Z1528 u96 96),Z2365,Z3384⟩,⟨⟨Z735,Z4148,Z735,Z735⟩,Z1741,Z2594,Z3758⟩,⟨Z1045,(R u6 Z1918 6),Z2786,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u7 Z1968 7),Z2811⟩,⟨⟨(R u65 Z396 65),Z4007,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 Z1384 28),(R (R Z2222 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z625,Z4080,Z625,Z625⟩,Z1579,Z2401,Z3500⟩,⟨Z849,Z1783,Z2684,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1148 71),Z2005,Z2838⟩,⟨⟨Z457,Z4025,Z457,Z457⟩,(R (R Z1454 u25 25) u61 61),(R Z2297 u61 61),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u70 Z670 70),Z4110,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1647 1),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3642⟩,⟨Z907,Z1829,Z2742,Z3854⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3968,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 (R u89 Z1249 89) 121),(R u57 Z2076 57),Z2859⟩,⟨⟨Z495,(R Z4043 u84 84),Z495,Z495⟩,Z1490,Z2335,Z3337⟩,⟨⟨(R u7 Z706 7),Z4128,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1715,(R (R Z2565 u52 52) u58 58),Z3708⟩,⟨Z1006,Z1879,Z2766,Z3880⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3984,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,(R (R Z2167 u105 105) u122 122),Z3052⟩,⟨⟨(R Z577 u92 92),Z4061,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1534,(R Z2377 u112 112),Z3390⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4152,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1745,(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨(R Z1055 u69 69),(R u6 Z1925 6),Z2791,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3933,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1113 7),(R u7 Z1976 7),Z2815⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z4011,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u32 (R u28 Z1388 28) 32),Z2257,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4085,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1584 u96 96),Z2422,Z3524⟩,⟨Z863,Z1794,Z2694,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3951,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1155 71),(R u48 Z2022 48),Z2843⟩,⟨⟨Z466,Z4029,Z466,Z466⟩,(R u89 Z1460 89),Z2311,Z3317⟩,⟨⟨(R u70 Z677 70),Z4114,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1659 1),(R u57 Z2490 57),Z3652⟩,⟨Z921,Z1839,(R (R Z2751 u113 113) u125 125),Z3861⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3972,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u89 Z1257 89) 121),Z2126,(R Z2883 u64 64)⟩,⟨⟨Z507,(R Z4047 u84 84),Z507,Z507⟩,(R u32 Z1497 32),(R u48 Z2343 48),Z3353⟩,⟨⟨(R u71 Z720 71),Z4133,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1722,Z2580,Z3716⟩,⟨Z1022,Z1889,Z2771,Z3884⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1348 u25 25) u59 59),Z2188,Z3158⟩,⟨⟨Z586,Z4066,Z586,Z586⟩,(R u32 Z1543 32),Z2382,Z3424⟩,⟨⟨Z792,Z4156,Z792,Z792⟩,Z1752,Z2639,Z3776⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),Z2796,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z2803⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3995,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 (R u28 Z1376 28) 32),(R (R Z2195 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4072,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1553,(R u48 Z2387 48),Z3446⟩,⟨⟨(R u65 Z821 65),Z4161,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1768,(R (R Z2646 u113 113) u123 123),Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3938,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2824⟩,⟨⟨Z431,Z4016,Z431,Z431⟩,(R u32 (R u28 Z1393 28) 32),Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4102,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u28 Z1593 28) 32),(R Z2430 u112 112),Z3596⟩,⟨Z889,Z1800,(R Z2699 u84 84),Z3831⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3958,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1176,(R Z2061 u112 112),Z2849⟩,⟨⟨Z474,(R Z4034 u84 84),Z474,Z474⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3323⟩,⟨⟨(R u7 Z691 7),Z4120,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1693,(R u57 Z2502 57),Z3663⟩,⟨(R Z945 u84 84),Z1849,Z2757,Z3873⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3977,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1269,(R (R Z2143 u44 44) u58 58),(R u128 Z2896 128)⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,Z1517,Z2361,Z3378⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1731,(R (R Z2591 u113 113) u122 122),Z3733⟩,⟨Z1037,Z1905,Z2783,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),(R u7 Z1962 7),Z2808⟩,⟨⟨(R u1 Z377 1),Z4004,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 (R u28 Z1381 28) 32),(R (R Z2219 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,Z1575,(R u48 Z2392 48),Z3491⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4165,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1775,Z2678,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),(R u71 Z2002 71),Z2835⟩,⟨⟨Z442,Z4021,Z442,Z442⟩,(R (R Z1450 u25 25) u61 61),(R Z2274 u112 112),(R u128 Z3301 128)⟩,⟨⟨(R u70 Z664 70),Z4107,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2437 48),Z3632⟩,⟨Z898,(R (R Z1825 u44 44) u52 52),(R Z2721 u61 61),Z3839⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3965,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1214 u84 84) u96 96),(R u57 Z2070 57),Z2855⟩,⟨⟨Z487,(R Z4039 u84 84),Z487,Z487⟩,(R u32 Z1484 32),(R u48 Z2331 48),Z3331⟩,⟨⟨(R u7 Z701 7),Z4125,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1705,Z2547,Z3690⟩,⟨(R u28 Z953 28),Z1869,Z2762,Z3877⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3981 u84 84),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u89 Z1300 89),Z2161,Z2908⟩,⟨⟨(R Z574 u92 92),Z4058,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1529 u96 96),Z2372,Z3385⟩,⟨⟨Z739,Z4149,Z739,Z739⟩,Z1742,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨Z1048,(R u6 Z1920 6),Z2787,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3929,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R u7 Z1971 7),Z2812⟩,⟨⟨(R u65 Z399 65),Z4008,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 Z1385 28),Z2251,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4081,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1581 u96 96),Z2419,Z3501⟩,⟨Z854,Z1784,Z2685,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1150 71),Z2011,Z2839⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R u89 Z1455 89),(R Z2299 u61 61),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R u70 Z673 70),Z4111,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1650 1),(R (R u48 Z2459 48) u64 64),Z3644⟩,⟨Z913,Z1833,(R (R Z2747 u113 113) u125 125),Z3858⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3969,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 (R u89 Z1251 89) 121),(R u57 Z2078 57),Z2863⟩,⟨⟨Z503,(R Z4044 u84 84),Z503,Z503⟩,Z1491,(R u48 Z2340 48),Z3339⟩,⟨⟨Z709,Z4129,Z709,Z709⟩,Z1716,(R Z2566 u58 58),Z3710⟩,⟨Z1008,Z1880,Z2767,Z3881⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3985,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2168 u105 105) u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z578 u92 92),Z4062,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 Z1535 32),(R Z2378 u112 112),Z3410⟩,⟨⟨Z766,Z4153,Z766,Z766⟩,Z1746,Z2626,Z3763⟩,⟨(R Z1056 u69 69),(R u70 Z1935 70),Z2792,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3934,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R u7 Z1977 7),Z2817⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z4012,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u28 Z1389 28),Z2258,(R u128 Z3245 128)⟩,⟨⟨(R u6 Z641 6),Z4086,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1585 u96 96),Z2424,Z3566⟩,⟨Z866,Z1795,(R Z2695 u84 84),Z3827⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R u71 Z1156 71),Z2023,Z2844⟩,⟨⟨Z468,Z4030,Z468,Z468⟩,(R u89 Z1465 89),Z2317,Z3318⟩,⟨⟨(R u70 Z679 70),Z4116,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u65 Z1670 65),(R u57 Z2493 57),Z3653⟩,⟨Z935,Z1841,(R (R Z2752 u113 113) u125 125),Z3862⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3973,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 (R u89 Z1258 89) 121),(R (R Z2138 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z510,Z4048,Z510,Z510⟩,Z1499,(R u48 Z2345 48),Z3372⟩,⟨⟨(R u71 Z721 71),Z4134,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1724,Z2583,Z3718⟩,⟨(R Z1025 u5 5),Z1892,Z2776,Z3885⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3991,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u89 Z1360 89),(R (R Z2191 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z4067,Z590,Z590⟩,(R u32 Z1544 32),(R u48 Z2383 48),Z3427⟩,⟨⟨(R u1 Z795 1),Z4157,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1754,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨(R u6 Z1067 6),(R u70 Z1944 70),Z2797,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),(R u70 Z1951 70),Z2805⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3998,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u28 Z1377 28),(R Z2196 u59 59),(R u128 Z3198 128)⟩,⟨⟨(R Z602 u5 5),Z4073,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1571,(R u48 Z2388 48),Z3456⟩,⟨⟨(R u65 Z824 65),Z4162,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1769,Z2674,Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3940,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z2829⟩,⟨⟨Z434,Z4017,Z434,Z434⟩,(R u32 (R u28 Z1394 28) 32),Z2269,(R u128 Z3291 128)⟩,⟨⟨(R u6 Z653 6),Z4103,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1595 32),(R Z2431 u112 112),Z3613⟩,⟨(R Z892 u84 84),(R (R Z1820 u44 44) u52 52),Z2700,Z3833⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3959,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1178 32),(R Z2062 u112 112),Z2850⟩,⟨⟨Z478,(R Z4036 u84 84),Z478,Z478⟩,Z1481,(R (R Z2328 u105 105) u125 125),Z3325⟩,⟨⟨(R u7 Z694 7),Z4121,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1695,(R u57 Z2503 57),Z3665⟩,⟨(R Z947 u84 84),Z1850,Z2758,Z3874⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3978,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u28 Z1283 28),Z2154,(R u128 Z2899 128)⟩,⟨⟨Z526,Z4054,Z526,Z526⟩,Z1525,Z2362,Z3380⟩,⟨⟨(R u71 Z730 71),Z4139,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1733,(R (R Z2592 u113 113) u122 122),Z3735⟩,⟨Z1039,(R u6 Z1912 6),Z2784,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3926,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R u7 Z1965 7),Z2809⟩,⟨⟨(R u1 Z379 1),Z4005,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 (R u28 Z1382 28) 32),(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,Z1576,Z2394,Z3495⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4166,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1778,Z2679,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3945 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),(R u71 Z2003 71),Z2836⟩,⟨⟨Z448,Z4022,Z448,Z448⟩,(R (R Z1451 u25 25) u61 61),(R Z2275 u112 112),(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨(R u70 Z667 70),Z4108,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1640,(R u48 Z2444 48),Z3633⟩,⟨Z902,Z1827,(R Z2722 u61 61),Z3840⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3966,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1215 u84 84) u96 96),(R u57 Z2072 57),Z2856⟩,⟨⟨Z490,(R Z4041 u84 84),Z490,Z490⟩,(R u32 Z1485 32),(R u48 Z2332 48),Z3333⟩,⟨⟨(R u7 Z703 7),Z4126,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1707,(R (R Z2562 u52 52) u58 58),Z3696⟩,⟨Z963,(R Z1874 u5 5),Z2764,Z3878⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3982 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u89 Z1301 89),(R (R Z2164 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z575,Z4059,Z575,Z575⟩,(R Z1530 u96 96),Z2374,Z3386⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4150,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1743,(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨(R Z1051 u69 69),(R u6 Z1923 6),Z2788,(R Z3905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R u7 Z1973 7),Z2813⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z4009,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u32 (R u28 Z1386 28) 32),Z2252,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z632 u69 69),Z4083,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1582 u96 96),Z2420,Z3505⟩,⟨Z858,Z1786,Z2687,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1152 71),(R u48 Z2016 48),Z2840⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,Z1457,Z2304,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨⟨(R u70 Z674 70),Z4112,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1653 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3645⟩,⟨Z916,Z1835,(R (R Z2748 u113 113) u125 125),Z3859⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3970,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 (R u89 Z1252 89) 121),(R u57 Z2080 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z504,(R Z4045 u84 84),Z504,Z504⟩,(R u32 Z1494 32),(R u48 Z2341 48),Z3341⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1720,(R (R Z2567 u52 52) u58 58),Z3712⟩,⟨Z1013,Z1883,Z2768,Z3882⟩⟩,⟨⟨⟨Z315,Z3986,Z315,Z315⟩,Z1322,Z2170,(R u128 Z3095 128)⟩,⟨⟨(R Z579 u92 92),Z4063,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1538 32),(R Z2379 u112 112),Z3413⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4154,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1748,Z2627,Z3764⟩,⟨Z1057,(R u70 Z1938 70),Z2793,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3935,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R u7 Z1978 7),Z2819⟩,⟨⟨Z421,Z4013,Z421,Z421⟩,(R u28 Z1390 28),Z2259,(R u128 Z3246 128)⟩,⟨⟨(R u6 Z644 6),Z4087,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1586,Z2425,Z3574⟩,⟨Z868,Z1796,(R Z2696 u84 84),Z3828⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,Z1158,(R u48 Z2025 48),Z2845⟩,⟨⟨Z469,Z4031,Z469,Z469⟩,(R u89 Z1466 89),(R (R Z2323 u105 105) u125 125),Z3319⟩,⟨⟨Z682,Z4117,Z682,Z682⟩,(R u65 Z1673 65),(R u57 Z2496 57),Z3654⟩,⟨Z937,Z1846,Z2753,Z3863⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3974,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 (R u89 Z1260 89) 121),(R (R Z2140 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z516,Z4049,Z516,Z516⟩,Z1500,Z2346,Z3373⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1725,Z2586,Z3719⟩,⟨(R Z1027 u5 5),Z1895,Z2780,Z3886⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3992,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u89 Z1362 89),(R Z2192 u44 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z592,Z4068,Z592,Z592⟩,Z1547,(R u48 Z2384 48),Z3441⟩,⟨⟨(R u1 Z798 1),Z4158,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1757,(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨(R u6 Z1071 6),(R u70 Z1946 70),Z2800,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2011105 ok2011105)
