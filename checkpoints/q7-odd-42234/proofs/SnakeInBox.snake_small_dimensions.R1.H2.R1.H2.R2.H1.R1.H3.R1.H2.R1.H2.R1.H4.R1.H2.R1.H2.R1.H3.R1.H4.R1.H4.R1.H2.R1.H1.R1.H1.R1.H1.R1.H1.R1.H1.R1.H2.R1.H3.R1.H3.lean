import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389492796) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 116558433779736) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401697948) (lf 122060556427466)) (node (node (lf 385041) (lf 3244321) (lf 385041) (lf 385041)) (node (lf 128104447385737) (lf 1572966) (lf 128104447385737) (lf 128104447385737)) (lf 55530505183301) (lf 1008928926708908190)) (node (node (lf 117110136348821) (lf 3342691) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 120410416439491) (lf 56631493189671)) (node (node (lf 6241361947) (lf 442375) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 132505178579145) (lf 16980484301))) (node (node (node (lf 1597587) (lf 8523726910) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 123156577386536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405471) (lf 68725987057749)) (node (node (lf 1695903) (lf 3211569) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 7822338331541218279556) (lf 141302345490641)) (node (node (lf 13745439023113) (lf 1089543) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 14832738507) (lf 66527500754985)) (node (node (lf 14832607389) (lf 835591) (lf 14832607389) (lf 14832607389)) (lf 105565532881048) (lf 51132995510293) (lf 69826438291535))) (node (node (node (lf 581639) (lf 3260675) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 15033368672) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 88520954912905) (lf 1572869) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286643) (lf 6375989319) (lf 131957033566408)) (node (node (lf 14966595743) (lf 442385) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1827033) (lf 508967238012370992))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 95668720124038) (lf 12886425658) (lf 95668720124038) (lf 95668720124038)) (lf 5033746499) (lf 53332690034767)) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 1032312) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769540) (lf 468429893160960036)) (node (node (lf 102815008792731) (lf 983045) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524836) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 123705863954585) (lf 835601) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 119311307448473) (lf 141303419314385)))) (node (node (node (node (lf 548871) (lf 141304224653533) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 10201382936) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 122060489179290)) (node (node (lf 647175) (lf 3195173) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 1572990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 981897982156300482) (lf 468430992672604198)) (node (node (lf 4093878293) (lf 1572871) (lf 4093878293) (lf 4093878293)) (lf 66524279136297) (lf 8855378520966094717072) (lf 132507057823917))) (node (node (node (lf 73733) (lf 141304224686273) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 11275272232) (lf 99517145063587) (lf 99517145063587)) (lf 105015844126878) (lf 68725718556749)) (node (node (lf 139273) (lf 3277113) (lf 139273) (lf 139273)) (node (lf 11745452195) (lf 138552693194836) (lf 11745452195) (lf 11745452195)) (lf 8412670172896167501956) (lf 141302345474265)) (node (node (lf 31338296188949) (lf 1089553) (lf 31338296188949) (lf 31338296188949)) (lf 7084346957107568115856) (lf 15906513101) (lf 62129454227497)) (node (node (lf 2214846487) (lf 983047) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 414377900465750036) (lf 13503584176538181550126))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 12482723894) (lf 56628003282983) (lf 56628003282983)) (lf 141300197630113) (lf 123709890928797)) (node (node (lf 3422773267) (lf 3211591) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 468418346611163204) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 14227767301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286629) (lf 14027448523) (lf 16040960203)) (node (node (lf 12819095703) (lf 1572881) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 14966907031) (lf 132507192107217))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (lf 3615931174303144902723) (lf 69825498701855)) (node (node (lf 83417800140907063963435012) (lf 3342675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468971) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 1032197) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 62127843418185) (lf 68726792429645)) (node (node (lf 123708011454621) (lf 983057) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 52233044189267) (lf 9445818464107210014896)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754468831452) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391523) (lf 10201579544) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705583) (lf 68725987057755)) (node (node (lf 9961593105864873607174) (lf 3227943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 436900847076114464)) (node (node (lf 10256632915856606773254) (lf 3285391) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11215841098488869093392) (lf 5436448837) (lf 62129454243941)) (node (node (lf 10537361557) (lf 14227767303) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 5704933395) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 141304157569216) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (lf 106115691323553) (lf 105181121517887267174711324)) (node (node (lf 1187977) (lf 3309885) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 14630568026) (lf 1417261) (lf 1417261)) (lf 12027628456416746422278) (lf 141302345441489)) (node (node (lf 252219172996677640) (lf 11274616837) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187619) (lf 8707854109071898132676) (lf 66528037642313)) (node (node (lf 4228112411) (lf 1032199) (lf 4228112411) (lf 4228112411)) (lf 270248416591036442) (lf 119311307415701) (lf 1974385))) (node (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 14630469686) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 16107044966) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 15033171973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986916) (lf 13893198023) (lf 15973843146)) (node (node (lf 1318945) (lf 14227767313) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 15101272277) (lf 132507192074417))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 12483231802) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 111063963566275) (lf 12913288357382577569822)) (node (node (lf 99516071190675) (lf 3342685) (lf 99516071190675) (lf 99516071190675)) (lf 4058562945784431853606) (lf 1486230763086635074) (lf 129757943210148)) (node (node (lf 120409073868947) (lf 1105937) (lf 120409073868947) (lf 120409073868947)) (lf 30239992635415) (lf 101553901283135817486237712) (lf 13429788191944442740780)) (node (node (lf 8265006124671624741008) (lf 1032209) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138589) (lf 423388948615282714) (lf 9445818463007429755056)))) (node (node (node (node (lf 1204359) (lf 139104060407996) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 12886278184) (lf 29140078370853) (lf 29140078370853)) (lf 11732412989545260630046) (lf 51133398294557)) (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (node (lf 1342104577880981547) (lf 138551887888456) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 117111747322053) (lf 141302345490653)) (node (node (lf 10671546515) (lf 3187075) (lf 10671546515) (lf 10671546515)) (lf 106114751783085) (lf 7315497029) (lf 66528037642343)) (node (node (lf 12684894365) (lf 15033171975) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 1744981) (lf 62129856897103))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 106115557171361) (lf 123709890977949)) (node (node (lf 1204243) (lf 3309887) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 14630764634) (lf 3288703013) (lf 3288703013)) (lf 13893181639) (lf 8302034753247350751392)) (node (node (lf 88520954929289) (lf 442373) (lf 88520954929289) (lf 88520954929289)) (lf 3691405331) (lf 6376005711) (lf 132506789388489)) (node (node (lf 6375858207) (lf 11274616849) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 120960776315028) (lf 62129722695761))) (node (node (node (lf 7379382255801213173892) (lf 3162383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 16107044918) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 16107110512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906181) (lf 59930430971941)) (node (node (lf 50031738707987) (lf 835589) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524872212) (lf 16040714439) (lf 15839346858)) (node (node (lf 10625473221738958618640) (lf 15033171985) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658900734477227884572) (lf 15101272217) (lf 132507057856721))) (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 14228652116) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 15101321423)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 13893214411) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 11274616839) (lf 1286173) (lf 1286173)) (lf 252231819058266134) (lf 123709085573321) (lf 16175177901)) (node (node (lf 3422855203) (lf 10200989720) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 122610379350219) (lf 6577340466))))) (node (node (node (node (node (lf 286725) (lf 8389361724) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 119856968712216) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401632412) (lf 122060556427418)) (node (node (lf 647185) (lf 3277089) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 16107700336) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 1843297)) (node (node (lf 6641530511650192507012) (lf 3178861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 13893198019) (lf 61029808136231)) (node (node (lf 2214830101) (lf 1105974) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 132506252353741) (lf 16980484269))) (node (node (node (lf 1597603) (lf 8523595838) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 125355600674856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105565935583406) (lf 53332555767837)) (node (node (lf 1695919) (lf 3244337) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 14227914836) (lf 11611234467) (lf 11611234467)) (lf 8412634141899923931268) (lf 123710025113761)) (node (node (lf 18143619768329) (lf 1106053) (lf 18143619768329) (lf 18143619768329)) (lf 132503030833321) (lf 15906480331) (lf 57731273269289)) (node (node (lf 8117414157133615939732) (lf 1106022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716906541208) (lf 50583239802948) (lf 69826438291503))) (node (node (node (lf 1122439) (lf 3326211) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 12080578612) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 139103053766813)) (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 138553498501216) (lf 7315365933) (lf 7315365933)) (lf 40136939708425) (lf 6913040483)) (node (node (lf 101715631349909) (lf 1572997) (lf 101715631349909) (lf 101715631349909)) (lf 33538661834789) (lf 7449731143) (lf 131957033566376)) (node (node (lf 10671579287) (lf 1187894) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 1777863) (lf 508966138500743216))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 69825498701915)) (node (node (lf 46731190542357) (lf 3195219) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 16912466044) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 486444291670442020)) (node (node (lf 120407194837147) (lf 1089656) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524820) (lf 62127843434569) (lf 62129722662957)) (node (node (lf 123708011454623) (lf 1187942) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 123709622395033) (lf 141303419314353)))) (node (node (node (node (lf 286739) (lf 141304224653501) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 1810525)) (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681115943859833552900) (lf 53332555735073)) (node (node (lf 30238247673875) (lf 3342701) (lf 30238247673875) (lf 30238247673875)) (lf 62125695688749) (lf 1679437) (lf 495453140528185382)) (node (node (lf 6241361941) (lf 1572999) (lf 6241361941) (lf 6241361941)) (lf 66524279136281) (lf 8855446076609906966672) (lf 139104396091597))) (node (node (node (lf 172037) (lf 141304224555201) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 138549740404776) (lf 125905424130211) (lf 125905424130211)) (lf 106115691389105) (lf 68725718556701)) (node (node (lf 270353) (lf 3178813) (lf 270353) (lf 270353)) (node (lf 12550791339) (lf 14228111444) (lf 12550791339) (lf 12550791339)) (lf 1630279) (lf 123709890961569)) (node (node (lf 252219172996694036) (lf 1187973) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855234388183685070992) (lf 14832738501) (lf 66527500738633)) (node (node (lf 4228128799) (lf 1106040) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 50583239688212) (lf 16175194319))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 1572918) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 5570256915) (lf 3227975) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 15301804132) (lf 15906218155) (lf 15906218155)) (lf 468414498119122952) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 14228168788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286613) (lf 14027448519) (lf 16040960171)) (node (node (lf 14966579351) (lf 1573009) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 1826967) (lf 132507192107185))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 31338833158153) (lf 125356808634426) (lf 31338833158153) (lf 31338833158153)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 83418980732527781374738436) (lf 3178845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 1089662) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930791) (lf 62128917192781) (lf 68726792429613)) (node (node (lf 123708011454617) (lf 1187960) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 52233044189211) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204357) (lf 140754468831420) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 53332555816989)) (node (node (lf 1302673) (lf 3309863) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 13422608456) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 87421443301523) (lf 3309935) (lf 87421443301523) (lf 87421443301523)) (lf 11216124826914795126800) (lf 6241787981) (lf 66527500755045)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 6107586627) (lf 9298240007367613317292))) (node (node (node (lf 1220741) (lf 141304157438144) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 12886376500) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744817) (lf 123709890978005)) (node (node (lf 1319057) (lf 3162431) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 131956025983066) (lf 3020251173) (lf 3020251173)) (lf 98531217785703672605851654) (lf 123709622460577)) (node (node (lf 88520954929301) (lf 11275378728) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 1695823) (lf 66528037642281)) (node (node (lf 6375596059) (lf 1106046) (lf 6375596059) (lf 6375596059)) (lf 279255615845777434) (lf 121510330671253) (lf 62129856946281))) (node (node (node (lf 79791760605864921497911300) (lf 3260685) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 15033172022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 983142) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 59930162520101)) (node (node (lf 1269787) (lf 15033475168) (lf 1269787) (lf 1269787)) (lf 270246767524986900) (lf 14966972619) (lf 15973843114)) (node (node (lf 53328528793629) (lf 14228267092) (lf 53328528793629) (lf 53328528793629)) (lf 68723570810925) (lf 14564368585) (lf 141303419363537))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 138550948364346) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1613893) (lf 15101321435)) (node (node (lf 117108257235091) (lf 3162463) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 1486237360290627659) (lf 1062977070777794724)) (node (node (lf 837756402579759250) (lf 1187975) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638307581975) (lf 101553901350691461298487312) (lf 16175177957)) (node (node (lf 1335331) (lf 1187966) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 423388948615217178) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 1153060608667254972) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 11732696719070832476190) (lf 68725718605901)) (node (node (lf 1433735) (lf 3260715) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 13422805064) (lf 96218878664867) (lf 96218878664867)) (lf 125907840344261) (lf 123710025179345)) (node (node (lf 711652314142883974) (lf 3219847) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751783081) (lf 7315628109) (lf 62129454243913)) (node (node (lf 14832378013) (lf 15033491552) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 51132995625029) (lf 62129856897071))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 123157382692916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197728441) (lf 121510733455565)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 125359358771296) (lf 4094042157) (lf 4094042157)) (lf 13893165251) (lf 9445746397716005191840)) (node (node (lf 101715631349911) (lf 1089590) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 7449747535) (lf 132506789388457)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 118761551593620) (lf 508967238281003088))) (node (node (node (lf 7379454313395251101828) (lf 3211535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 983094) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (lf 128106595131529) (lf 59930162274341)) (node (node (lf 10404224882845128286226) (lf 1089638) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 16040845519) (lf 15973564586)) (node (node (lf 10625756950164884652048) (lf 15033573472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734476825231388) (lf 14564270233) (lf 132507057856689))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 14631305306) (lf 97318121808009) (lf 97318121808009)) (lf 55530505150531) (lf 15101321375)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 120410282221763) (lf 57731273482279)) (node (node (lf 2214830107) (lf 11275395112) (lf 2214830107) (lf 2214830107)) (lf 279253966913847318) (lf 132505178595529) (lf 16980484325)) (node (node (lf 6644080675) (lf 102264782405656) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 122610379350171) (lf 2072701))))) (node (node (node (node (node (lf 155655) (lf 68726725247036) (lf 155655) (lf 155655)) (node (lf 3615787041520735256611) (lf 123155503644696) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298010295745849426076) (lf 999920078253801626)) (node (node (lf 253959) (lf 3293473) (lf 253959) (lf 253959)) (node (lf 128104984289417) (lf 1572984) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 53332690051153)) (node (node (lf 7822122132367603810436) (lf 3195245) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 14698537163) (lf 495453140528414790)) (node (node (lf 4093911069) (lf 12482723847) (lf 4093911069) (lf 4093911069)) (lf 66524279136309) (lf 132506252353737) (lf 139104396091621))) (node (node (node (lf 873787397950718084) (lf 69826371108926) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 11275124776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 105565935583390) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550774955) (lf 131955623329876) (lf 12550774955) (lf 12550774955)) (lf 8412670170696942895236) (lf 141302345490593)) (node (node (lf 31338296188951) (lf 139269) (lf 31338296188951) (lf 31338296188951)) (lf 132504104607917) (lf 14027432133) (lf 66528037642341)) (node (node (lf 1302559) (lf 16107044871) (lf 1302559) (lf 1302559)) (lf 105565532782744) (lf 50583239802900) (lf 13503521126143398363182))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 30239321546787) (lf 138550545711156) (lf 30239321546787) (lf 30239321546787)) (lf 141300197695665) (lf 123709890928845)) (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 15033417824) (lf 11879686315) (lf 11879686315)) (lf 44535120453641) (lf 6778806339)) (node (node (lf 119309428007061) (lf 13422362629) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 7449862223) (lf 128108407095464)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 1777815) (lf 132507192107241))) (node (node (node (lf 368645) (lf 3178773) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 53332690034719)) (node (node (lf 46732801155093) (lf 3227987) (lf 46732801155093) (lf 46732801155093)) (lf 3154468903) (lf 8560226109437932765320) (lf 486445941139210276)) (node (node (lf 102814874558611) (lf 16912449541) (lf 102814874558611) (lf 102814874558611)) (lf 101167217803412) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 106113677893785) (lf 16107044881) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 1008925627771322520) (lf 132506789224625)))) (node (node (node (node (lf 548883) (lf 141304224522429) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 10201530392) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 53332555817045)) (node (node (lf 647199) (lf 3309861) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 119860189937736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 53332622934096)) (node (node (lf 30238650343447) (lf 3162479) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 5167996997) (lf 495452590436827174)) (node (node (lf 6241624093) (lf 13422362631) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 6107603027) (lf 139104396091565))) (node (node (node (lf 303109) (lf 141303419248833) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 11275321384) (lf 99517413499043) (lf 99517413499043)) (lf 106115691389089) (lf 105180088500219139439820828)) (node (node (lf 401425) (lf 3195197) (lf 401425) (lf 401425)) (node (lf 12550758563) (lf 123159932829786) (lf 12550758563) (lf 12550758563)) (lf 56629748359235) (lf 141302345474257)) (node (node (lf 252215324504653832) (lf 10200743941) (lf 252215324504653832) (lf 252215324504653832)) (lf 3691421747) (lf 15906480325) (lf 66527500738601)) (node (node (lf 6375612447) (lf 16912449543) (lf 6375612447) (lf 6375612447)) (lf 279256166205636650) (lf 121510599237829) (lf 16175194287))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 13422362678) (lf 56628003266595) (lf 56628003266595)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 3025491222364862709779) (lf 3342663) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 468418346611163144) (lf 13060754226330580041762)) (node (node (lf 7969822186296669536392) (lf 14630469637) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638464533) (lf 14966989007) (lf 15906463915)) (node (node (lf 14966841503) (lf 13422362641) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 1630359) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 3162391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 2066251531580122365960) (lf 12483084346) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 83418980840616371454885892) (lf 3195229) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468967) (lf 1663051) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 139271) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 62128917192777) (lf 13429734148748914294828)) (node (node (lf 7084274890716363292816) (lf 16912449553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 51133398278171) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 140754468700348) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 11274731560) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 51133398294605)) (node (node (lf 1433745) (lf 3162411) (lf 1433745) (lf 1433745)) (node (lf 32438613270563) (lf 131954818023496) (lf 32438613270563) (lf 32438613270563)) (lf 125907840311491) (lf 53332488618016)) (node (node (lf 10268893331) (lf 3342703) (lf 10268893331) (lf 10268893331)) (lf 11216124826914660876304) (lf 7315529805) (lf 57731273498697)) (node (node (lf 14832345243) (lf 14630469639) (lf 14832345243) (lf 14832345243)) (lf 11511308765289750265880) (lf 6107586579) (lf 1957999))) (node (node (node (lf 1351813) (lf 141303352131776) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 109963242962996) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 1450129) (lf 3211583) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 14630715482) (lf 4094009387) (lf 4094009387)) (lf 12027736546106338197510) (lf 141302345441441)) (node (node (lf 84122774184073) (lf 12080021509) (lf 84122774184073) (lf 84122774184073)) (lf 3959873587) (lf 5436465227) (lf 62129453998121)) (node (node (lf 4228112407) (lf 10200743953) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 120960776315076) (lf 62129856946257))) (node (node (node (lf 110512261243017) (lf 3293453) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811084653856798556166) (lf 15301640246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 16912449638) (lf 15906218149) (lf 15906218149)) (lf 128107132035271) (lf 55531981545509)) (node (node (lf 50031738724379) (lf 15301640197) (lf 50031738724379) (lf 50031738724379)) (lf 252230719546621972) (lf 16040714443) (lf 130857723052202)) (node (node (lf 53328528793625) (lf 14630469649) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810909) (lf 14564368537) (lf 132507191877809))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 12483280954) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3211615) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 113813212455107) (lf 127558718357668)) (node (node (lf 981871590655615122) (lf 10200743943) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945638) (lf 114912858317001) (lf 16980517101)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 414381199000682522) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 69826438225983) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 11732696719070564040734) (lf 68725718605853)) (node (node (lf 1695879) (lf 3309867) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 125908377215173) (lf 141302345490649)) (node (node (lf 1253401) (lf 57349) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 14027432139) (lf 62129454243881)) (node (node (lf 12684861589) (lf 15301640199) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 51132995624981) (lf 69826572574799))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 125356405981236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557105825) (lf 139103053766869)) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 15033221216) (lf 7315267629) (lf 7315267629)) (lf 927851487757353094) (lf 9445746397716005126304)) (node (node (lf 119307817394327) (lf 12482723845) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 6375989323) (lf 128108474212521)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 120960574849172) (lf 508967238281003056))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 92370185240710) (lf 16912449590) (lf 92370185240710) (lf 92370185240710)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 46731190509587) (lf 3244369) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719403) (lf 16107159664) (lf 3288719403) (lf 3288719403)) (lf 128107668971721) (lf 486445941139456068)) (node (node (lf 10404368998033204142098) (lf 16107044869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 106113677910173) (lf 15301640209) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 123709622493385) (lf 141303419347153))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 15033958496) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 14967070927)) (node (node (lf 117108525703317) (lf 3195235) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 13758980291) (lf 61029942616103)) (node (node (lf 1946378261) (lf 12080021511) (lf 1946378261) (lf 1946378261)) (lf 279253416822489110) (lf 132506252353743) (lf 15906676941)) (node (node (lf 2886000675) (lf 12886147096) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 121510733373595) (lf 68726792364093))))) (node (node (node (node (node (lf 286727) (lf 68726725247036) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 125354526933016) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 120960977551514)) (node (node (lf 385031) (lf 3178789) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 16913006716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926090784102505085681668) (lf 53332690051105)) (node (node (lf 7822230220957683957892) (lf 3244397) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 14698504387) (lf 495453140528414758)) (node (node (lf 6241394717) (lf 12483354682) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 8265082710607389065360) (lf 132507057823949))) (node (node (node (lf 1089541) (lf 141304224686305) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 131952670539816) (lf 95119098552483) (lf 95119098552483)) (lf 105565935485086) (lf 68725987057693)) (node (node (lf 1187857) (lf 3227961) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 14228062292) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 123709890961617)) (node (node (lf 18143619751945) (lf 1187845) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607913) (lf 14832771277) (lf 62129454227529)) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 46734747664404) (lf 13503584177088541343790))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 12080627764) (lf 56627600613411) (lf 56627600613411)) (lf 141300197695649) (lf 139103322218709)) (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 15301656676) (lf 11611234469) (lf 11611234469)) (lf 44535120437257) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 13422862408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 4058707078566841499718) (lf 131957033337000)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 1827015) (lf 141303419363565))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 119859250413626) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 69825498701903)) (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (lf 4228243499) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 16912523388) (lf 120407060603027) (lf 120407060603027)) (lf 103366241058964) (lf 53331750395977) (lf 68727060930605)) (node (node (lf 123705863938201) (lf 16107315312) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 1794139) (lf 9445818464107210014928)))) (node (node (node (node (lf 548899) (lf 139104127525053) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 53332555817037)) (node (node (lf 647215) (lf 3211559) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 53332622934048)) (node (node (lf 10256524826167014998022) (lf 3211631) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 62125695672361) (lf 7315497035) (lf 1908841)) (node (node (lf 10805813403) (lf 13422878792) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 5704933443) (lf 139104127590605))) (node (node (node (lf 565253) (lf 141304157569248) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 12080037940) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744825) (lf 105181121531399715726917660)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 123709890896033)) (node (node (lf 252219172996694024) (lf 10201636888) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959857203) (lf 15906611405) (lf 57731139051561)) (node (node (lf 2080595991) (lf 16912539772) (lf 2080595991) (lf 2080595991)) (lf 279256166205636634) (lf 121510599237781) (lf 131957436039342))) (node (node (node (lf 79790579942186610048679940) (lf 3195149) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 14227767350) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 15301853284) (lf 12685025453) (lf 12685025453)) (lf 468418346611146760) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 14630821978) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 16040730831) (lf 16040681643)) (node (node (lf 8191210140627843104918) (lf 13422960712) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 122060287819926) (lf 132507192074449))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 131953878499386) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13624729795) (lf 12913153249393756454942)) (node (node (lf 86321931657363) (lf 3277149) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 50033081278531) (lf 129757943210180)) (node (node (lf 120409073901723) (lf 1187847) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680279) (lf 101553310987325458780586000) (lf 13429788193594314162220)) (node (node (lf 8264866511433774596240) (lf 16912621692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 423388948615282762) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597573) (lf 1153060608667254972) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672799) (lf 68725718605909)) (node (node (lf 1695889) (lf 3195179) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 13422755912) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (lf 97318524526761) (lf 6241755205) (lf 57731273498665)) (node (node (lf 10805813397) (lf 14630838362) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 12470404363979179180050) (lf 69826572574823))) (node (node (node (lf 1613957) (lf 3162371) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (lf 106115557171377) (lf 139103322218715)) (node (node (lf 1712273) (lf 3277119) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 138553095848026) (lf 7315234859) (lf 7315234859)) (lf 13490512067) (lf 9445746397716005191888)) (node (node (lf 101715094462613) (lf 12080685108) (lf 101715094462613) (lf 101715094462613)) (lf 3691405347) (lf 5436465223) (lf 66527500509225)) (node (node (lf 6375596055) (lf 10201735192) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 990910679573102740) (lf 62129856946225))) (node (node (node (lf 6198790635083801870468) (lf 3326221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 835638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 1032294) (lf 15906349229) (lf 15906349229)) (lf 128107132035269) (lf 59930430971973)) (node (node (lf 50031738740763) (lf 15301910628) (lf 50031738740763) (lf 50031738740763)) (lf 270245118056103956) (lf 14966972615) (lf 130857723052202)) (node (node (lf 53328528777241) (lf 14630920282) (lf 53328528777241) (lf 53328528777241)) (lf 11658617006051033448476) (lf 15101272265) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 13423345736) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 123710025195679)) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 120410416455883) (lf 129757741613220)) (node (node (lf 981886983952629915) (lf 10201653272) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253966913945622) (lf 132505178595533) (lf 16175177933)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 423388398255423514) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 8523726942) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 53332555767885)) (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 123159530176596) (lf 11745468587) (lf 11745468587)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 18143619768341) (lf 1105925) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 13758980293) (lf 66527500755017)) (node (node (lf 14832345237) (lf 15301927012) (lf 14832345237) (lf 14832345237)) (lf 105565532881064) (lf 46734814781461) (lf 69826572574767))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 12080431156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197728433) (lf 121510733455517)) (node (node (lf 3422724115) (lf 3195205) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 131956428636256) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 119309428007063) (lf 12483338298) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 7449731147) (lf 132506789159081)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 990910679573102740) (lf 508967238280806448))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 95668787273862) (lf 1032246) (lf 95668787273862) (lf 95668787273862)) (lf 6644342851) (lf 1826911)) (node (node (lf 46732801122323) (lf 3293521) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 16912449656) (lf 3288719399) (lf 3288719399)) (lf 128107668906121) (lf 486445941139456036)) (node (node (lf 10404369013426501156891) (lf 16107217008) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996881045) (lf 1712209) (lf 68727060930661)) (node (node (lf 106113677910169) (lf 15302008932) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 123709622493337) (lf 132507057660081))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 15302393956) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 14967070879)) (node (node (lf 117110136316053) (lf 3309923) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 14698520779) (lf 61029808365607)) (node (node (lf 4093878299) (lf 12080701492) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 123709085556937) (lf 15906676909)) (node (node (lf 3422871587) (lf 109961363914776) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697964) (lf 122610245001371) (lf 8389492828))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16445854b2392de249c05380db01c62c2a41dc91b107520f641e847d16452c6658c8090988315b43dd4c3f865a0dda61ec0e106a530ee1cb89ca987325bc49380a70216043457d4c3784861c1a61ac3bd138d30ce32f8602986321340364c2f870a270a616c72b18492bde57b884e962310241de483990722c42615c409078e1142614c0e50b49309e0728352984b120c36e4c2381221e9443088f91225308648c88ce880311b428f84a687ff100403b83fe971720a460f8b790f162e2a60fc815102619445dc4bbb8b062eea5bcc3f716f1307629485250ddd306660c864b0f1e204260ccb7b1831306e0f4864d0d75306640888130c9a2de260bcb390a11305629584a0982714ac2534c0f98161e3c3c88c0e9823302c3c6878b181f2c7c03e8c0d87ee2052605c81110260fd458f4c09871a301e0268130980b06f40e48450963f190c58f4c03873a07ac0a74c018bc61afa5ffc3f306c52ff633c86b697f708c40124bf9892e00925d3c19b0a5e2e9a5fbc32708992fd612c828c97e71d743774bf1893a16fa5f7c2d300f92fb63218b0297d70ef4148828f04122fa617d826097cf2f3c49c4bdd97ba25625f2c091083222de42f8911116d2f8e121870a97c308dc39d86f0915b246c4564bdf8eea20425d4c63d1031018e031893912c20e445cac02d00562f3a031c06312712e0e11b873b16eb1dcc37841258a722ea2031c961126a04944a0838b124e00ac014802712b225a45c1893102620e5c0e8806312ca0fcc409881508aa0d8c2978321033e01f2031c1d112c20e2c5c18931128204340318925172a20844118b750f2e21644ae8839170221f41e381db0d0e200a5edc397172d2e061cb8b80972b00b4014840906e6103c49e83dd08a2113c1848397172923ce48c88f2824b2584084802f005625040928965105620a44b4895112ba25643cb871916e60dcc383870b103e2f6c3f984ab0cbe25142d385cf0ba62522092c12512d12f6e01780290e622f325acc02f00562d625c3c3dd06c12e0e1258b86824b00a40158961071604c44a0810d126a04944ac8bdb06e6103c5c3893d12620f741cb8361170608dc5eecb6d12a92f6e4a0806500c6000c410882316ea1e5c3d1885910b6257441c883d105a22ac44b8951052e1a1c40183d7066a0eca431c397064e112a422c091108a218a5ecc3cd075d2f5e2b6869297ab05c43044bd38fee169a5e8c46b09792f3e1968354979b15b42674bcb87d220625e4c78700f92f1e1f98814978b1e8440f4bc38cce20925e0c3f306c12efe24e86ee977b1e2c3f84bbb8f0e1fc25dcc78b174d2ede3cb8bb58d861c125d9c6c30e112ec636187970e221c1a5c1c71317052ebe18080a4975b12ac3824125824a24e25d5c6670d262ea629d881e974f1e3403e4125824a2e941c58960974b00ac0148130974712642da4875923221d25d0c1cd084d2e7e411854510412e76048815d10b621de48d887697371d7c3888b4a97331e7440f4b97864e114a5cac26d12612e4e1f483be9723127c03e4b8f8cfa14143044b8d892616d25bdc79100f92d6631085aa824b04945ac436f8cbe207a092c939024a25042048153005a00ac1b78969081e24f45808b7a9717193c4084b57805e00ac5ab4b858cbe208a5accb59024a06bc5c289389713198c4114b878e4200b40148270970b018c000895912d20dd419a815b10ee20f442d8b75924a247441188210a8a2dd25c1cb7112a92e06193845496ff141c3044b778c66180a5bac7a301212d6649c8b7716b204941b88b7512c12df6193828e96eb24c44ac870f048600b401587190e2625744aa8941064e2dd25bdc35512692de61fa807c96ef24e45ac812506e20dcc4988243005a00ac4a0895912d22db44aa8b7312ba0c9c39d8b7586aa24d41cb823705112dce3cb882096db1b0c5b64b71846e0d825b7c75f12a92db6017802d0dc12dae308880296d312bc3824b679072225414b4891922e22425accb5912712d961978b63805a00ac1aa4b61893a13aa5afc77b10252d7642e88cb922e232a5adc09110b620f444b829696b3092c4ac4b578b1a169a5aac3f31025226e488889a96a70cbc1e6835096a30cb41c08354969f14ac03e4b4d89061b825a5c6c30dbd2d263b2876700d92d1e24f85b106ce0fc45a2c3ef00f92ce62908b3896871bd4378852d0f1201f25a0c6f50de214b42504b3f855a1d6a59ec16902e205bc59e802505420a9c03e84f701492cf60b4816f09f6140403e829d01492cee28382ad00492ce62918810966f28140728a3a966b035c2d24b33841e1bda598c0d706a92cbe1df81cd0c052cb60b88602965710841df4b298906168a593c24b06e92c962978750964720ec0084b2181be1692584c011043e2c2258fc64100f92c761f68b0296371d4c3ad82d70a4601f258cc85b162f01b458ac83d109d2c4e41c80df162320dc0084b0f8a0e1d62586c0e716170044584c06d106e24644264b078e4a1b7a582c85912322362581c7830f0201f2580c3dd077d2bfe207882095fb120c5474afb849e094457cc011012220ec48d885a95ef20f457ac85b01212bce236875095e303fc2dd4aef947e1c645204aed95461c645524aeb94960e145194ae995ce2b2c569871115b12b9e5738ac70e322b22573c7130e4a2b42572c03301a206440b9809300f9) (ReplayFast.packedGroup 6 0x11c5d74d07806600dc2dd4d058b1a2ca2681c98b01493406197832d149133fe48c885899fb00cc01b85bc921b24644864ce5865e0d42671c483099132fe23986dc99531c4436e4c858ee61fc259dcb3b13d52d4610e8b5098cf1fdc2d24c638d861c5c6494b3b98c627cc4f78cdf13ce182c59d80b7016a02cc3ff88030eba0f1c3f68795104210246334bf9881232fa59dc9c313e627bc66f89e700de01cc30589e31676102420789cb138e20b432e8ce30ffe200c1e38bf898e306143474bf98eba203c4f189c3016a02cc058809500e224ac4b983bf077a17f40b88bf913be1b0c3a882ad0f2a1f341308707049626ec431824105152fe649589730ea21f341568bf90ddd2cee6548109138627bc66f89e700de01cc59d8ce50cb92cee4f189f319be279c4078c73016e02d44b980970c16338c3ff880310421d741e387950fd61d443a985fd0a0e2cec2d785cf095612f439f8c8518e12cee283892b12e6035459d8025138e082465b8367137d32a64f189c319be279c67289f313de203c037892b12e601cc305865d106632a43ff880310420dec1bb875d078e1e54125832d066a26ec4df89c70ea21d4c1cb8b3b01f20d8a631ccdf13ce270c4e589f31052313c4f98c631041338e389871f13be273c2e98ce299df30ac4104cdf8f62025404b8cef1386278c3d789f30f2e20844078409081e271c4e58c4f07c6202466f4cfb846e0a1a67cc0e50b5533be4f789e319de270a67bc6c30ebe309267ac7950ea533ce24185aa99e30e742254cef8f62025404b89f30f5e1e5c407860b0ffe200c4108aff0eba0f1c20489c719bf1d442fe83be99b3112c666c4091041324608d8b6181a60efa407cc73016e02cc0378073101e2d8432a8cd90cb52d864eb8b610c8e276c64889e719be27ca648cccd19222d82666cb610c8e276c4eb89f30cc63332631c0b7016a318a627c0b50166313a675c6c30ff12d865b089df101e01bc039865918e602dc05986bf19ca279c4f78c6f8c1632c25fdcce513cd2d864f9880f18de01bc03986590cb627bc63980b701661afc05a80951256025c30589e316c21ffc40189cb0eba0f1c41689e70f5e1e5c41084090ea2112c284802108da11bc2dd85cf026e040a5b0c9eb0c16278c67189ef016e02c44958973138632a43ff88030eba0f1c5b089cf093a138c2dd86f7096e03e45fd4b6193c631cc5b08ceb0b6603fc37b89b7041e08dc4dd824b19db01341384ceb8b761bac1b34b6193c624ac4b98b610dde1bc42e78497041e08dc11889bb004a092c08a8271009a26da671c70f0e3e338a674cca91385339e3ca882096c325cc04b8b6117a21bba672c82d1395338e5b089ce98df31bc6718c9113cd338e6378cd513e6275c4ed8cdf99ba278a637cc6f101e275c6398cc719be279a5b0c0b701622d82663c0b7016a331a66fccdf13c533863318c7a99bf02dc05986bf13b627cc66ec79718b1336e2b684c898df1e5440789d718e602dc059806f00e627cc637865519b31afc66ac82b139531be3238c5913b5319639c8bbe98b3198c40f480f93ae01bc039860b18de1aa42e885d70bb2274c32d89cf0b1a2ca44ef880f0d52182c2e889d30bae273c2ec89b70b1a2ca44ef858d012a025c3d78785102630a462c89be901f26dc2c6860b0b4a168c2398c29137e27cc4f18cd5101e1e1463289e719af10245b94cd5816e02d43f68cd38dde326e64d86f698cb035c4db80b5016631941b384511981334639c87f090bb21740484ccf8716270a467c06d109a246446784f098df275c03780730caa31bc32c4ccd816e02d440f8c638f2a318a637c9f313b6198c2e989cf016e02d4059860b18f6207c41189e70f2a10244e5882918dd332e048885f1222220c0ec4cc98f2a1fb2637cc6f0fd9331e3c287ec998b1d74661c60b0ffd330611b83a4997f04241bb4cbd855a0f1265dc75f0db932e63ae86f0996f0f344014cb582120352647c24b06f1321639c89e30d86277a639cc8f18e627bc4f9865f0c1632d464289e6996b02dc05a881f19671ffc3ca875d0fd932c63af87fe988b1b0c6224caf9602271a656c7af0ea1323e04b80930d321a042fd89c318e627cc32f8833195a10bc21d8823081e323a656cc7313de27cc32f860b016a02cc4118803195710241e3844a995302cc058837f070a0e2c4df89b7194f175407f8150994b1d743ff4c7398e6025c049863d0c8e1a02651c39d139532863ae8812993f12ac62e4c9781ae325a64ec0f906cd326e11b874699330e7c07f83a4992f11cc2dd4c95843a2d2a639cc730cbe27cc64589e70eea02dc05a8c91191a1fb2649c21d0dc1324641489ca991f0efc4e34c8d8f2a207a645c9f30cbe3212644c75d0db9321e2588b5d012132164f18c838f2e207a640c0e506a931fe3618c7d84961c1a63dc56d0d1931e62f7881f09da31de3ca875098eb1dd44094c7380e601bc32e86730cb531c6384824b137531be407845098db10244114c6b878e200a634c4ab09c5319e22889ca98cb035c0728363137d318e3ba87ec98c31e543f54c5f8c161af262ec7950e09316e31e860098b30fcc4e54c57878e206262ac1d50d25314e31b8814979b120c5e64c518ada1f0a627c409081e11441f189c6989b120436e4c4b904e2042624c4730b79311e3ae8818988b092c3844c438b1e)) (q (ReplayFast.packedGroup 6 0x12fc4c989d1129226444e9894b0d861e843d187f91b261d743b4876b0fd616042bd83bd05560a94052807d034a05e458c4d9390021ffc36e83d507a6189422e8d9180da121c42888c1922e23026c7cc59153a264c4e9894b077a0a941b78b1f0c022cf43014d8d8f622aa43af87bb19622c162898b049b170b8416f83749b130aac1de4d8785560b626c2c3c70779360e1e38d8181ae0d4a6bfc44d1ab60a426bec91b117d35ee3ae875f1af32aa46bbc3e3102535d61f18d11102d35ce65c87bc9ae303440c881069adf08241204d6b80aa051a6b3c20b0779351e30887fe9a83182c34744df858e0ef20decaa3149e098c4e889491322274c4a581bd09be1b3c39e8d2f146e2a9c19683851a8e2aac6a6844d089e0c241938321154a1e5c3de87c10eba157c6a08a011ac2204c5544d61870a1e5c6b1832d1042105c20a8d609ac7093c36587069a831cf42ed805503ca35042754d4d93a6252c1e383e307c20f7c1a88d671551351e52784bf13a6252c6a38309064e0c8421f8aa515561e5c3de87c10eba14546a68b05955627444c8882f0d06207c41081250ade06e420a8b049a8f1cf46978a37149e0cb455383851ac6274c4a58d47154a20b469883c707c20f7c1a88bc900fa083c379c49b0de5351e4e98d4715561e5c3d889d312962aa441785d7103e197c6b583c707c211041ef880300fa182c6b6c57f0d7135ae22581e31ad3264c2eb89d3077a173c25c87549acf01f4107849b100235963ae86f2916f1e643cd8091116e106a6b1c5db00aa05340a780d708920d54107829089bf274c4a58aa109be2aac6ac8aa5064e1cfc2268d5d878e0f8c1f083df155201f42c088010eba1fc26acc7971aae2aa41f1844d061232843de4beb9a860efa26fcbeb037a137c5558d49154a0c9c552882d153e20a455489d3129634c41e383e108820f7c401807d1a6a182c3088795153a0dbc27f86009aab15c4582cb050121352655086c313a6252c3cb8d19048635241848321087e1ef43ae875f155235364158d4d153d352655089d30512083c36f875f1552351e1f1882b1a61137e55089d312961cfc5528aab0f2e2edc2558d490bae137c54f882f1a8e0f8c3ae8d310642353640c8b1f18b22a726a5c2ad07793526555881f0cbe173a698c3bf1a86112a5f5caa1037a252c2ed8055029e077c5f58d4d1552352c6aa4beb8bb601540a7899308921104698873f17d534c62ed8055029e112452789d112922a9455587970d8612fc1318d470ec21d8c68c8bb7048609442558287041e1b842398459090e138c460855f122e1f044518310837b293c131899313a225244c889d3129604240de86cf0e7a34bc51b832d15562a9c6a4838506ee0de420b84150486093c6988a011ab22aa46ae83091ac20c9c5524d618f2e1ef43e08767024a024442d891b1abf213c4448b49044603841aa4d5d889a0a246adc3c71aa7083c1a84d318e7a045c2ed8055022a0a3c146831b0456029401284b91a61352639e8a4f1a5e28dc19681091ab628041c18379048635244c98d529ab734bc51b873d0bb601545538385065a0de4121828f051a11241078b3102a1354e5b0811b03860efa6a8c4910ddd35261e3843f1aa11d5615580a4837b293c4c989d315421b0c5538aab0eaa3524500838b1ab22aa46ad8aa5064e1cfc6a9844d037a0f1c1f0880103de1d742c287f09ab71e5c6ab4d5987c6113c5b081bd0235355e3af87bd10020c241e3844c9a931d545508aab1296045c02a8d4d155235246aacaa5064e1cfc2268291051e0f741ef82070481353602a85db1326274c4a583e3089a113c18d832103ca029403e84b90aea138c2468c130a5a205a3aaca4f15422a9c55586c30212264c4e9894b0eaa28041c58d4d154a0c9c39f882d1aa607440de844103de04bc08d8077032e012c00f836304820a426a9c73f064e293c69a844b0f2a0f1c1ee8707104228dc121836d1aa30d4410782889a9f06f42208c909a9b2aac52786c31326274c4a587971a3220841b68d4d15521d7c65888010ff2207c30585e9078e172c54e83bd077e2cf43004d4d90562a7c1f1899313a6252c5b0811b0386072c0de881f0896198c1908a9d163e180a3aac9931296176c02a81151a9a2a94193873f05220a3c103802504c212dc17d830309ce13a420087dd0ea9353608a8055022e2a8455589d31296352c55483e3077a0efc6a6875d103206541528b1f02e935363cb8d469a972aac6a4c7970ebe351e36186df0f7a1c1c107830904860a1a6a2c58503d234ca6a1c1bb031e07ba6a0c49b00f934fe1e388009a7b1d7c4004d3b8a0611c269cc73d0ddd34de41685850fdd34d64e9894b08a6112c41483c707c20f7c554880100fa1d742c087ea9a672f243f84d318922139a697c3dd16e134b627c850300fa00941f08d2b82ca0efa694c49b0ddd349e1e283bd03262c6a692c37f070a28dc691c3dd089534860488cff108d347e3ae875297931e245e44d1d8622024467f889e918f24644634d1b8dbe1b9436284869a331b0c3cb87069a2f0cd420783ae9a2b2bfc52544258c06180416b8193167201f2211c425013e108a638c62718e2200a689c6510c9e01f2688c64b0c9a01f2687c07900f60ff2686c7130e11342e1b28361033a04125a0cb41006e1bd2612c6c31849342611586f0975f) (ReplayFast.packedGroup 6 0x2c5622981d1162936d6142899313a6252c1ee844d089e0c2418d83210f821f0c58087950eba06ec0c780a500fa36ce27c87509af30cb450089d1129215b43dd87c10eba0af46c583111142246c4278d791b462d226bacd75155136ae29586f68eab1ddc27f8750850b293c55381bd15160a145528327105220b45558aa9153e1d541bf839d072e280451b884d909a21666d4832d1a62098c4e8894913222164410881f082a199c048885b1236213c4448dab1b66200c1e9806d0a2a146434a84cf0246049c1bc835503ea088a42cc32d1a622a9445f88590cce14ec2a1868d099a1ff4093835290b30cb46a787950eba36a455289d112922644048885b10c2246c47c884f122636ac6d98aa110061cec1e987eb00da157c28c868d09921e9440e870306e9213669889d1129226446d2884d123221646da8821103e105433380909b6b25244e88da5109a246442c832d1a6226446a780910f422a8a6d6cc6b08951d565278aa7050a2a94555882d153e20a45548d31064e27444a489911b5a208440f84150cce024442d891b109e1d5451b832d070a36a46d28db310060f4c03683c70a2a112c0e886949b6718943fe806d1b630b041a847559326274c1ee88630eaa2c041de82ff037636be3d580a49b5b293c5538285154a2aac4168a9f10522aa40de8a8b1a620c9c4e8894913221e543aa8a37065a0e146a78da9117e074422583c71002200c1a983510c4a1a2c160806d109a214c48c891110b2220c04881d90a86049c26648bf9b520cb41c28d4f0f2a34c413189d1129226445d5809110b6216448d8919109e22fc4238da50eba36ac550873b0fd6157c3498695103a18943fe848b06ee0d4c090804e891713342678459091536ae3b4876b00d936a63138da787aa200a6d2c8010ffe0f541e9862500d9353e17782ed06e934c620b8d2d8cd2208a3aac3271326274c4a583dd10c61d543ae83bd1a620a9415682ab03be029469687508eab0f7454f899313a6252c3ff860b0c222a746988b01077a077c59e86010cfa1d5257bcaf716910a1655581bd15160a141ce8a01149e0e5c51b832d08760dfc13189d1129226446a7882b15522d84222c821082a105c22287671b462d24426884f1232246c42c88a101220c442b187c09b4703841ea83529a9f1ec454f8d4f105d368611a8d9f854a0b626c9c4151631363e19683851af70f545f488029ac3354c37c4be983160d4a142caab1af62aac1428aa70f62293c13189d1129226444a587fb105e2d845518be90612112421f83bf0f7a1d743af8aa11a5e1bc451b8d7104f635845008d498bb205425f4c28515562d845538a4f04c62fa41e383dd088228dc692832d1002363c40f4be995461ec43fd882f15560a140de899313a6252c22583bd03d60164148828f1a9208ac5f44d8f8cbe1d7c550875d13a225244e9894b078e0f841ef880310aa0d4403e860b03f6083c3fc86f90bd2147c3008a9c850b2aac1428d7b95520f8c4158a9f1a9f363c5b0c79715452c564c989d312961a4c34a865f0cc6182c54e86010c062cf469342858f621fec4178aab154e293c0de8a8b04c6264c4e8894913a62a8c3a087970d9e34bc51b832d070a358c410881f082a197c222875d10aa0f1c58a830908920a145b048558ece200c1a883530446062c446885516912c5622583bd0d6a07ac0f182ab1a9e02942e785590aa21d42222c8010f7611141ea83d30ad22c526b9c06d10ab23e442a4d698fe61b725b0caa70f62293c0de826313a225244c8894b15461d043678d2f146e358450085d9180605445b087c1103e041c2af865f1abb067c35c4d4d8eba1bda68cc611153932463f485290fdd2d766978a36888b1ef440083d3062109e60848378837b2a8c0de839d088a09e455283270e7e274c6ae83bd17d6161469b874b0fe109e66c98263149e12fc0de837f073a0e5c51b844515560cb44e98d4d16ba2a8439e827908a232445f54279861209e46b94c919326078c40f865f192235a25aec6c3176e34646bd82510dba11645ae4d9d88c61c126aec9d3129635726cdc1e908a136563618aa09a9b0f1c1f18aa910021d7c550873d1a99364e52781bd072e28dc2228aab065a2a8c6afc795097e27444a48797154a0c9c39f8d370fd22a7c3ae87730eea2a8455486c31b261fe241dc83b00212fae5f5845096bb27444a48d7b16961b7410f87bd0f760c4428888a5090e230e47c88c2960b0364066444596ba2a8439e81bd06fe293c1cb8a37087611141ce8a01097e098c4c989d3129636541df83bd15462aac6af8b05154a207c416865f153e316454e8169167a2f2430086ef093619726afc99313a6252c4158a9f18b22a7459e881f0cbe18044048b1f058e1bc2582caab154e358c19689d1129226445548d6110420b8458287671abe0c4448d88a0960b2aa43d887bb160a1ffa6afc7671abd365e15583069b2b2a8c5558797154a1e544c989d312961dcc6c6c753054a1fac15585810af601f40528161077d2d760de8a4f072e28dc21d832d097e27444c88aa315561b0c6ca870704a23634552882d153e207c334866701222d746cb4d8d955636344158d8f153d36565558aa3037a293c1cb8a37087611141968797154a1cfc414882d1552365454f4d9986222c560368b151141365e36187050ff2118c2584d958f2a))) (q (q (ReplayFast.packedGroup 6 0xe5c6974bd180922f4260ac0371829304e01b8c12897b012425e44a5806e129202dc04300b5161e05b85868b1702dc2c54589816e1622081c033020504160198104820f00cc083432b816a0caa194c0b5065107b605981ec83e302cc0f840578086015a02cc04300b107be05981ee8237011408d425f808e097a250c03709410976023825c84c3011c130425b808e096a253c037094d128e01b84a2895300dc2544241806a090211ec035047908fe01a823e847700d411d4d438166350a5d3c0331ae1100601b8400906f1b0c36486cb0022088c41b8919110d2d763be86f095db2e2454f41bd837a2aac5538d45072e28dc527839d140210bc1bf8b5d1326274c20f8421014a14cc2048aed153e15f45d388209a6b20a469a4d45837a2aac5ae899313a6107c21080a51b2635146c64da580aa053a6c9c1bd15562d744c989d3083e1084052882d1b1b2a7c576c40910421e545764d878a0a18026bfc5050eb135862ba84e29abf19f43004ba7865a0c9c55189d1129226443ca8ba71abe1fbc3f68a8b0e761d7455086c30dba208c1ba837708ee06dc0858afa9a8b264c4e981bd083e1084052857d064e2aac2048d451042274c4a5879519fe1fb26a2c3e103d2115269ac3e3117e1152699c5050ea134ae0f2845495db1024576882297d7156c2a687ee96c31fa42a787f096bb06f4555840915462dcc5524aed8cc62a742828b8f07761d6a42dc5050ab906f60de8b5c909f1054410484d80aa05420dec1bd0e1e274c4a58aa3109a213c1f083df00fa2a9c5768713064e16046998aa0909f213455181bd0e1e274c4a58aa715da1c4c1938aa108a23514226839d17d521365278aa3109a06f438789d312962a9c57687130f8e2a84427885b078e0f741f083df146e01f4196849b1ac1216e0de8aa715da2a8c3898aa1109a1f1c387899313a6252c37786f110b6126c11a807c96bb2a2c55181bd0e3e2a9a426cb5d109a06f45b08aa6909b21345aec3271ab206f259ec74d0c0d216e37786f1092208ac6958024909b06f4553884d15161c7c551484f86fe0e145ae484d837a1c3c4e9894b109e0f8421d844107be01f469a8aa70e1e2a94392884c90ab08d4378484f9556293c5538855037a264c4e889491322274c4a58aed105220b45548a9f1afe0e5c51b8821103e34c420a86670cc6024454e885b1236213c6d2875d077a1d4459e83be9aff06f455187131542112c576870f1326274c4a58773077a1d443f582ab054a15242c080a503ba01f242ac1bd10aa0c9c6accaed154d34960c7844e90ab06f442a8aa7174f1e545b0c70f15462bb438987e90ee62a8242ac795037a1c3c52789d312962d845528327154e21541e383dd07c211041ef8a371a4a01f41968ba715161cac5508bc90fd614946b04ba78f2a274c4a5858119fe1faa42acb61154a2a9c41683270f2a06f438789d310aa12fc3958aa10ee61d443f585490a3a161a42cc9130f4921565458b61154a20a4554882d153e0c9c3ca81bd0e1e264c4e9894b1b1a1d7467f87ff0c222a740b483be909b2a84222c77d0ea2147c3774285838e0efa0dec28513a6252c2228aa5064e2e9c42c8445154a0c9c55381bd151621541ce8a01072e28dc527837f15560a144e9894b103e197c4268a9f1ab20f1c1f0843907be200c03e860b1aeb160c35e4d59949e06f45458aa7155621541bf839d14020e5c51b8445154a0c9c4268a9f050a264c4e9894b08a207a40f18d7519fe35626bac99313a635d26bcc0d9025535d63d68dae9ab31fb43f485830afa09fc03e8d87014921662228aa5064e0a144e9894b10b22e9e55483e308a222fe4098ba7102921663ca8445154a0c9c55381bd151621541ce8a01072e28dc527837f15560a144e9894b117e0f1c1f083df100201f43ae88590fda160c54f48bf8f2a1114552832710aa0e5c51b8aab050a2a9c0de8a8b149e274c4a5845103a222fc54f81e919fe1fb41de8583054a01f267fc7770ef201f2222c1bd151621541ce8a01072e28dc527837f15560a1413189d1129226444e9894b16c2111455483e31af22a7c5a481e90c9a114440b83090eba1ef25a4cb0310252bde15283bc888b0cb42224855850a293c55381bd1326274c4a58af7153e21545528327089a114c1e383dd07c60f841ef81eb146e2aa403e8059065a0e142c1880106a235fc3ae820f0e761fb41438aa115461e5412186d30e0d215657b8a9f154e2aac1428a4f037a2a2c4e889491322274c4a58cff146e2d8442a830906421f043de85630eba35d41c2832d1042105420b809110b6246c4278d7b1691355e0c5880290ab2d845278aa719fe28dc1c2832d050a098c4e88949089a0f1c1f18aa91aae200442a8d6315452d865b08aaa99ff2aac1428d2f154235645514af7954e2aac1428a4f037a2a2c4e889491322274c4a58af7154a0c9c2268453078e0f741f183e107be074451b8aa900fa0cb41c288bf06a2200428582c11a6236a44108bab1b252c5667f809095ef293c55381bd15162aac14289d1129226442b68db5146e0cb41c28b150f761f041848d8b089a114c1f181d115521a4c3338af6962b293c0de8a8b0ada36d451b868315560a144e889491322274c4a587950f3e1e7458a830906421f0c3ae875115ee2aa41f18817089e066c2908b1f0ca92bde6988da915ed) (ReplayFast.packedGroup 6 0x25ac4f98e5315c539862ea85b49cab2b0c4a98e54998f331c728cdaf14b938463078d078ace1a32663c81f1c221e546638d071286394a683ccc71ca2341c5c54e5f841e1bc272ec6f50dde0b5411d4c1d983a161a71dce3b14ed396e2da881b093e2de272cc3c904320d4270dc8670c261a2c58b812f0432386a72bc27504e607d412b4e518ef63944408880f1a2616b401a86f69cab276c729c77b1ca2344c4084e518f22204c16982c90dee1d4c3ac84970aaa305a708ce11103d393e2d280e51be1393640f8e4b8f2a391e3bd87511022204c59c8e469c931dec40888130dde14ac723c1a10ca939160728e438c1a1692720c40f164d38fe20783769c7b157c3ca87e69c77251c4e78e0c9c2338443cb8a8313ce257c7064e39893a2a6a718ce31159938de4ab8e3593be3832719c30d0f8138c64ab89df1c1a29fa717c4131c5b104458c4e2b950a258c4f58e0c9c53253c4eb8ab71c1a29ea713ca45137e24dc7068a329c4b05645854e23945624cc710c9bb1c1a286270fc9b7125e383270ec86910a1386e19786130c1e30c41e4835719ca02ec1c680ea9c33146c6184e178ada133270ac96b13e638345444e13815e02ac3494e1192b6278c7068a809c1f2b0c4a989db14fa383670086510c9e382e5818b79102538264eb801d0032006c47e4e07929a26544ea8a1f156a08741c78df89c0b122400888c48967119429b85a50b46037c26085110965380e19787f89bdf37bc0ad4e01902220541fb8b028967122445e88c710721b2c2594dff90e221726fec1d91bf7210c44148d583b213c446a88829bf30cbc3fc835519ca1b1436380e701be0f2441c8c311bef187c6fac4850b4537ce43e81d89be31634306868d0d1e0494429888303b205ec2f84def90ee2bd229ac60d0ff216942f885ef0d8a1b1c34680bd0a6a2be26f6c68f1756187c58c4deb94320e3c5194de99bd20e241c78a2e9bd3284c6f3c3851429379619a83749bc72b043088ab49bc315342ab84e89bbf28643948a829bbb0ab46934ddb92c22b044d489e915b22834347868d03ae07546ecc56b0aca2c626ebc10107e20d8a6eacdd5142a0e4c4fc4dd587160e244fa4dd3838e05d26e8c393009a09d26e7cac50c222ae26e6cacf0e5a28b26e5c1c103dd37265e4807d093e1bda6e3c2ff060608326e2ca5b14e236bc5704dc3855a33fc3a94dc199fe1d426dfc0a30aa61d6c4cb82ae9b7b155c2a984709b7736dc5304db9881e292a6dbcdaf149536d60e381729b5f103c4114d9394222b145168a9b0ada01342664c45959e28b456b8c4514bd363601a803306c935c63e687d70ea135be24c84e298331ca43998aca80b702c402d498f931e30643ff4d458b76067c2da4c1990020f3451d861114712ede19582d113670b143a949af996e1ffc3af8a3c935701e40b949a78ea2265c3c949a38ea6267e37b89938412264a4cdc36506c60b4c11e498f931e1ffa4cbc75105961d6a4c9c2c70475263e534861114cd262e10d8b4a930f20ac60c49838e222eda4bfc71316d900964af802492f7252c4c14977928625fa4b9c93b12f5259e4b3897692e3254c4b9492b92c625c248fc96b123d246e4a3891a923324dc48c4917925e245a488c95b122124164ab8904920324cc48048ff927e23fa47ec94f11f9029649580a491f324ac47c48ed925223b2021c031008500e649080389177009c45d4923806a351202dc03100b5015e018805680b300c402c405181520142027c0a9009d014e054805280a300ec028404f8076013a029c03b00a5029649180a4803b0074052401b8036029200cc019014900964d380249307264c012497f931600924bdc983004925de4d7802492e7266c01249719356009248fc9b30049246e4c78024923325fc012491792ee0092488c9a3004924164cf8024920325ec01248ff930e009247ec997004923e64b9802491db25c4012409b8136009204cc099004901260248024808f011c01240438086009201cc039004922ee48f8024813b02740124045808a0092036c8bb00d9004645d8010812323e404848df91f2237a442c8f91109214e48888529087244442148419222210246ac91111a9215e48b8856907f245c41f48a7922e229a445c917111521c648b887090d3245c434484b922e212a366c91b0d99218648d886091d3246c48248e7923623b2468c91b11a1225e48d88969113246c44448679236219a459c9191165225648c889490db246443646cd91fa1b32472c9010d99238e47f86cc8b2f239c2cb486191c6165a42fc8e90b2d215e472859681232184048485390be0242036c85700d92146428806c9087214c036401190860042420c841002120fe41f8010968f00dc5a348b78f2e22da612c71518492bee01f8afa917f02cc45f4cf78e3633da608c829182120de01688369a1b1b0c6864c958e2e325260dc82b18352e561c28b94821f00f40874313815a0c4a18ac0ad0629076605581d883b702ac0ed40eb805603aa076c02b01d90c460568310844b00b41124221805a0882111c02d0445044601e811084ab00fc12a4253807e094a12bc03f04ad12c602084b0896b010425a44b3808212ca244c02f0911121e01784868adf02bc2b7405180520142027c029009d15ce05785728ae302bc2b840538052014a074c02b01d135161638d6e9a5f)) (q (ReplayFast.packedGroup 6 0x3abe3bd86f09d2f2a244f9896b0755167e2cf8eaf14523a5c6f54eaf8b3e0e3c7578a849d771a142644eaf93d6258c1d54bed8906169a2cfc5e717da3a5c75f859f19ca0f1c7638ebb1d7a09b42078b5f14a937b675781d91bd909b6197835501ca037c7258e9316c6208441186690cce3b2474d8b1515ea211c43e889f186221dc73b81d902ba1a541d985670ad607f4028831304d93b2617182e905da09b41d9826f02ba1cdc43c884b00a13b1e1978b630e5a3b0c6fc8ec5807600fc1384ec3815202b413a4295852a0ec22cfcebf0b3d38561d682930ea51cbe241872f0b461fcc5a6459f865e167c1aa46e385c60bb4137459f8dc627a44d489eb12c625842cf8e149d830ba458c4ebf865e179c016821d042608647498ebb1d7a3ad4420881d082610446f68eaf03b2039474d8125178a1a3430f8e6f1ae6238e3fc85a708be238a75ec92112de303c4ce48419046199c33488211d26084c016832f10820864109821d005a0cbc30f8e771cde35cc57a87f90f460ba4471845f075a0d3c2d34ebb9252029c60789dc90832c84420858f0b46302e22f87f89083210441f887b10ba057475c46e392c627ac6078aca8b3f1fcc2cf86e30eba302a75cc2e907653aae75588169d6f2c5457a8c311cee12142d54eb59d26207c41086690cce104474dcb1510ba2bd46188e7708f22c8441f4bed8bce286474d865f0cd2199c54289cb139226244a08d15103a37e45f68eb49bf30cbc10e872d1cf637e275ace93065e204c40883c70c160ebc1d68b9d1643164459044798b1e11e42d14eb3865e0d4c06f89a913d237fe1bb8d4f1bfe043a751c4730ded3a6e1978823082610444e589c9131225047498e4b1bda3abc0ec80e51d463a6c1a94eb1878e2052757c87d10fe2c5473b8ead824a1a32755c3c7075e054c3014ea9859233d2753c4830dc93a6e1e38e9b10292fb67508bed08493a963cb8a809d47204c1e38c2696cf2d9c6184ea18ef6255a74fc77b10213a763de87bb061a376274dc64312862c0a74cc2a30ea53a5e49989bb07553a4e19783cb01ce0d4a29ac0090a6a3a4c5714e95803a00640234e939ca23a361978e8d103a28ac56f838f1d25218643087f89d2729741ba8e9184962b52747c04d04e53a3657f8a5c9d1721dc44b8297076202f40ae4e898efe1bda71dc04d099d377e3bd8ace8a6b377c29a4e358ec215ac3dd4e2b843a1b0c64a87a31c7538860ec86909bbf38846ef838f1c55377e710863d102a0f1c40883a71bbe3a1c3bd863d19fa38d2743c21d19c9377e31e881510220b5c3ae83fd033a16f4239877b0eea29fc6ef8e7f843a1b92710c63d19fa3882726cadb1c171e5c56a4d5b80da23c43184b9d85d22e72650cb7914f1109640a8425102114d64a589d314f20eae70086410c86382a004cca10012291c51b8a3b126a25f44de8a4514720eac51e8a3b1472198c72643ab8c1a163433185f11046055c20883ab0a690026650800915862b0473f8aad153e28847418abb071e16346ad4e858d921b2c57c4d5b865e168c239877b16be356c37b4e2d8b1a168c2f885ef1046207c0ab850d0a7e38b2741c38f0b1a27644a88999065e08743fc8e5906aa1b1436380e701be20e46188e818c2a37d273fc60b13b6254c7008a7c9cfb2af43cb8abe9ceb11cc2d34009994200244b489b113e228b45718aab157216343068ae1071e168c70a8acf1cea33941e38b5e9ceb11cc738c20f1c931dec37b4e15843a37e2703c3090f8100266508e151cea002433186690cce2a744a6899513aa2adc7038aaf1ce22bd442e8b1510fa392472c8e771852168c2d280e7162e14447334e778c46187c58b4e59871e392e1978e589c932a744ea8995129a0e3c197858f0b2220fc109835519ca039c072859d0792076458b86950ace15ac5468ab30e723922004ce151cee207c0048e07155e392c55b4e07871e0cbc10e872d1c0e39ee1aa88d58fe6167c3704009904610442098e130b1a18347188df10bde168c2d2868f0012022428680e711a939de70a8a9d1552208c40f8e4b1cee2a8273cc60f162d39de53c894b13a60e3c10e872d19ca0f1c1d48e011026182c3ae85f10fe61b7a73ace470cc62ad2739c79715fd39c62088e4b104139be10982191885398e25589829c8f0e9c6e24e318c1a38a62c68c289c4f163c2c888389c47187c6834e1b8b1a18345944e15865e28ac50e8a1f0cc6207c3ca8e151c8e288a70ac66310461044209858d12f224c44dc85349c1f1b1c41f4ca19c1e32847134cc78b2a20fa650ce15198e388c7318e311c5208741c7832f0e5a0d444118daf0812104c20883a919422adc5438e1b1c3d39b629f8b189c771b8457a8519162d386e4f689ad071e0cbc1a883c716ca16642ea85d3141e2a640268dd1061211440e88bab0d261a3c57a8b150ace386a70fc35501ae16e464b860b0fe617c2650c21d071e0d441e383550e5a32842ea85d31c2638ec7368e1f009a374406c8271061200fc22881d1175604bc42e8871022139b64a189cb102620543288b0299430d5406b85bb08e632843724e6b8ede01b44854e639cc638a63318e289cc736bc7158a5c9cab27844d08b189c2b38545714c978dc2325c1aa4cc79caa331c7318663129e275c7298ab69cd3164c3fc4e6783b21a52732c249048e2be2663ccc71cc7) (q (ReplayFast.packedGroup 6 0x1044209838d187a2aa44a489d113222a9c53c8e5910522a944208eda987b0e344118411082630f456f8a851052392c08e8dda9d9f084c1aa4c3d9d6a167c7b54841865e0f2c61e4295950a20a456c879f0cbe179c75a808712c2258c4f589a90cd2199c57a829513520e340728eb515ea2584197835504263b3a043c0e5071a199c334832f1ed6021c4208354852b0cbc15883c9163e30a43018ecd02a60a527b5c0e5071a0cbc72c8b6506aa084c768803d007604b27b4c8230822104c1c78e591ece2d946f6868f0d1a26b44c481d9105221fc4d2856b162d3ad605780ab0d2909b61c78eb504d93d9e1c78e929ecb0e3c7744f639bb2399a7b0cb151bb221f47334f5f852e0eca7aec3cf10020adc1d64e338f3e38ca7adc41308222bd27acc1250a8613327a8c76b131538fe19a8e3e801300247a88a469eaf208c208841310061ffc346859f079e145458c4f55881e28ba7a9c5e11df53d465218f4f942628bc6f4840f1e9b37941258a3e9e9314742c34f41937e006400e801b12313b7e2cf8b151e0e21f428a8e668013002476f8f411e913d2e2ac87ae9e93373c65b4f419dbe00247a48f41071e002476f8f4a9a33188468c4f4b9bc632da7a0cedf00123d047a4ca211e8f3bc450f4f419dbe00247a0898f931e2ab41e6832f196e3d161d785eb1045263e1e68e4b1d0e2ab4208841313b225444cc83a7131e32dc28d861d162e35cc57a89090cd62e643b64f438c2e32da7a0cedf00123cfc7788f15929a275478a4df39c26167c3478b15030637ca79fcef11dcf27544a68ee69e7b2a8c3cb8aa492db13c446b806d12da004279acead153a3bc63088cb69dbf3b7c5168ef11e330e0452f4ef19dbe28b456285e700123cd477841af835e030c0ae4ef1879a36a44f88969196e18947258d73113a3394109832f075e0eb478c8ef0834f32dc1e6832f06a6035c7258aab1d0e2b3c6d489f112d2182c31285bd10a2127443483af15363bc405e81af034e03ac026812e9e6b3b7c5628f3500113cee38786f49e6b28b42f383cd196e36a43128f349e7306d40d5812e9e6f1b0c38b86e09e6b27c44b4832f19ca392c1098d73113a3c441d88f3383623bc2798ccb71b52182c31283cd15563a1c567832f13e226c44b48ce51c960d4c10988511ae6035c434889d0b7a11cc24e8a9b0e6e3cbc0758ef9009a132c23284630ff13cbe05e83b11e230b9c14b4edf9dbe179c0048f1114423cac797838114a53cbe4ec89511e5b0cbc1e68cb71002146c72588ef03020eba795c40f14a53ca619783cd196e200428d8e4b1b4623be316884311dd3c8e1e689d912a20cbc65b880117d23c8628d862d11e2392c0364f119dbe00247888f211e4a3c8a793c01b12013c966f48a289e47208c33386691b5225e449889b91d830f3465b88010c4a0cbc67283ad10420b047604f219e020e0478fc38f14b53c76106809f04bd3c6e00d892a9e03179c65b860b1e023c545cac961172a24e278cc08b052d387670e80ea9e2f27444a485e7154e0e3c78ac32f079a32dc6d483af104618943348ef09e23103c7888a149a0f18946834f1383ee0acc14b4ba592f224c44dc841108260cbc1e68f13196e36a44008ce506a6189416080d9174a2c5c4218c311ae6207c57a887b112a24243ce815d0eda0ec410b82969e2725e449889b9079a32dc6d4880119ca18941608f07962e3c1c57a4f1180123b7c77e838f1e153c3e06b85b89e1b15843494f0b881e296a784c213052d3c1e333859f024a18946fe86929d97220c0ec4d79805600a4031812c974b10442078413065e199c343885315ea2e9443d8873162e0adc1d8815d1d9635e2782c49d0df13bf665b860b1e023bf2781c5b9154d3c0619783cd13d2274474389dd1dff02a4057835301ae16f4239849d139a1cdc2674efd865e2d8c2f38ee7996e18946d4841108260cbc1e68ce51c963bc41098d731dce0ec2774c41108263ba277dc49d0b693be66728e4b1def084c5854ef59c962c5a774ce4b162e2bd43338ee89de7125c2da4ef1865e392c1a98843017a3bbe43d815c9ddb17546c0cd810b713bae005800f0b2d3ba643f8af5024a07643494edf80123b7c7568ac49dbf002476f8ee29dcf227414b4ee5962a32dc314862b1c9630c2771c32f1dc30f3440083ad10421d7467ac29319e93b7e0048edf1d5a288276fc4110826179c756895113b22b0476ec38f065e0f3465b88011cb2339474983530a36084c06f8c3110ea22540ae8ec9852e0ec2756c621196d167e3338eac8a6b2c547648af48013002429a859e9db737643464ed994821e5c51f4ed7902a204c3c88b1e81bb2c5457a8e771d9a16942d1848508fa30c406e883a9dab3b342d1459f948a167c5194ed1962a2bd473b8ed11da73b342d24ed181c6036c764cc3108f220ea41ecebf0ff21b8419d883c9d7f1b1c362883a8b3f26fc49b83aa8a6b002429a8ac314fa276c4a983aa8a6b002429a859f14562b8c75f8ec9141d3b3e73b8c291d9b163c2c8883a9d97030c0884ec981ca0e344f689ad065e179c1aa8ebd10813b1e10582ae9d7f28ac75f838f15bd3afe2f38a2b15be25944f689ad023a3ad41368ebd881e297275ace4b1d26084c4208eb50826104440e8dec8b3f14d42cf80089d2f039c06f8c3110a220e4425824700a209c22cfc59f1d2d) (ReplayFast.packedGroup 6 0x3c1018860896b37c425a89a51052262225ac04d0e6e0e44333866915ea21740488775162e232c4528567062613342678a5904e6116412584b4822339641c888410cd2198c2cc8009081e0444528839110822d9432f832f074e393c42c4111872202ac03080a91d6a04c4097863101b223ac43681109c9f2074208840f0cce19a42e98e4f0e66385c7ad8dd91d3a2c5c28c8e3b1499385e020803b1c2e2632733ca4b105229626f8ca7710522a526f6c40f15cb092c6f248598c7a33f42dc860301ae0644068817306a6024c73346cd8cce19a4043832f00121b344d689ed145620bc1c787b114ba103c57f8d4f06ea024412588588d9b37b430586670cd2198c197800915ca26544ea8a1f140617541c78a510b72103c57f80d71bfe0ddc1ba83551a9e002c00680c70496087457a86cd0ff12b96305865f065e0e9c301860102a639e41c78df1136a17544e085b50b72345c28f80d715ca0f1c1aa8819043a1e444ee4e798cbe180c0a98cfd137627d42ea8a150b72345c07e8e67878e2c0c40c4df1865e0e3c6f8838f17d22d9472c865f0c16180c0a986850cce19a42cc832f1cce20841d982e915ea219c44b82970016084c07583549ccf393c3998eda9c9f103c52c88291b712fa61978be89bdb199c3348663065e002475a8ded132a287c1c78ee914a137b66f68a2b1be70e3c52e840f1d2237926f6ceb50cbe18f4301860102a633f43338669065e37b44dd893112f237a44fa85d5142a16e42da8aff1a9e345c07e851f10a60f1c1e583c900fa220c40c878d1ec6289a6f6c32f071e37b46f8c03d007e0de44c04ded871e2d9472c86670cd20cbc6f68821075e0ecc1e383cb05d2206442988831ec61dd452c8de504962b426f6c6670cd2103c2088f5b10a6220c5258897065e20a452c8f630796339414acf090761021e0438ac315820a5461ecdaf14a52e763058f6a852b2a7c51089d912a226641978009052a2ab4335866d1d062aec7b38e59173a18542f58b171eb62bd475c8820973b1634510838f0b4611cc3bd86f7041e264c67287590ea613b43ca85f507522082471c32f06a60ebc1d680df03662e7214ac5e714420e3c4ec8999065e29f44148abf1e5620845cf879f04da06dc1bb8a5284db214c47b866e810f002414a80871046104c208826d137225e450f8a1d0b1a1834727426d90461044209881f04da0e344718aa9129227444c88aa7153a29e44148e59154a1e744208f5b162e3764307868c91c738c461e8ab50c46187c471426d9046207c1368aa9129227444c88aa7153a29e41c78829154a1e747ad8e591bda184c73c4ded932227444a48b5b90461044209881f0f3a214c441832f1eda37cc1e5835284db208c136860d0c46187c4a6899513aa3d9455a426d90461044209826d156a26a44f48df084db384c7b440878cc619a4333894d132a275450f8ab7153a2ad40438e591ece09b42088f5b10a629ec73b8883105207645598dd90d290a56004829516b637b45158a191052289c40f8797144937b641184110826207c3058ded071a399c55489d3129625244e88991154e29e472c8829154a1ccc3ce884115ea2c5c285851b0a2e2de47b58e7f15413dae3bd88189ccf0e3441184110826207c311861f11c62b7c4b089a913d22a144148ad90f3a399a471c0e5071a208c2088413065e39645b283551c2608741098f6b1ae602245e28e6f11c537b641184110826207c1978ded155225244e88991154e29e41c78829154a1e7442988831cb23db45f4c3cb17d13db60ec8dd90d2537b66d7862314b6208c20884131b5e0e3c72c8b651c2626046f64b5b8c160cbc32f8b5b143a180c0a98979126226e433386691d6620847afc3b3075e0ad41748e7715e93ace2078a1496b71a1433386690cbe182c1978b5b071a3acc554894913a226445538e590c0629e40a9884110522a943998edb10420ecc3ca879f05262bd444b8b170ea60a5c28b877b0426080c3708aa09db720747ad87bb0a362c5a759c38d0d0e039475980a902613ace1c686670cd2179c0438adf12c226a47598821150a20a456c879f1ccf399c57a4eb3810e26a44b0838d0cce3d6c733ce4b1ced2d6e33386690cbe182c1978e6713a22644553838f1cb2180c0a98a4f081e2bfc6f28d4f076609145ad4e678bce399c4f489c1071e103c6f2824b13c1399e33386691cce2b7c4b089a914b6103c1c08aff1d660f245428e7710522bd43cf8ad89ccf199c197838f1cb22d9473b8edb1bb7103c4c08f5a852b00241d382951b5e371450a8a4f1382376c7b44295865e19a43338295137224c44bc8a29143a28546f4840f15fe2c846ff8de51a9e03946148af506aa07d476642958cce19a42f3832f1cce0e3414a89d113222a9c5278e59081e2bfc42083771bca353c085824515ea21dc44b815d1ebd0a562f38eb5010e2b7c52d840f052a2bfa043c6670cd23dac20880869ccf199c334832f1cce27444c88aa7149e0e3c774c40f15fe37fc1bb8de51a9e002c00680bb018e092c57a83550ff208743664e679d6a199c33485e71cce2b7c4b089a914b6103c1c08aff1d660f2c1e48a8510522b643cf8f609ccf0cbc7b38e671db709b401e803f06fa2602136c38f16ca09b2733c38f16ca199c334840f082236e452e898110522c547748a5910fa15ac7334ddb9046))))) (q (q (q (ReplayFast.packedGroup 6 0x2b84516838f065e38e652f837504962b5a6adc49d083921661a9849f0bd3035c2de441d8ba616d2088c08715c228b41c78add0e66002441a8ae313e226c4562832f1ab606e40888e8706a20d4c567820f01ae2164239849d153615b426784c90bd209a413385410f820bbc0488853117221cc20e83791b2702ec08748598b7a202437b45e988e612747788a9a8223021c5708009106a2b746ad81b9145a0e3c72c8ae313e226c44b48ac5065e0e9c1e383cb0bd2044442c8ab90cc2297c2058f6090b3284432f85d510b104460438ae1145a0e3c56e873313e226c44b48ac5065e364c567821d06aa035c0888ab90cc238e454d856d1ba238ec18684811dea2bd271cc5d3192e31263618ad6822318f462481109b27021c5628ae1145a0e3c56e873313e625ac1978f6b0ef6344c6c98a9b0ada38ec2398e218e8e1bba6c9c49d0ba63a242dd8b31841e2cc22f4c3cb078e021c516838f065e182c2f48a111b262b3c10e835501ae383e2ea85b89b27182c1e38f388bd3021c516838f0e6639642cc89f1136225a4562832f1b262b3c10e8e8d06aa183c2f480d910a21fe43628e0e9b27021c7b44d5b810e28b41c789b112d22b141978d931d0e0d4c56780d71ab631ec54d849d1c4228442f085ba9c433964399838f10821a3c34681d5024e3c8c1758e1f85c209ca6adc087145a0e3c1978d9306a2084c7438acf06a639642cc89f112d22b145f48e1f1ab6183c4288d7310d2227479780ea9ab7166457189f313e225a44b58d5b0a162de47b44e1f945a0e3c5f4832f06a6035c72c873313e226c44b48ac501b2387c3078ef90b261fe43648ad69c3f182c2cc89f112d2356c28b85130b7a38ec71c4d93810e28b41c787331cb22b8c4f889b112d22b1419783cb0752364c5088f6f18f62a6c2f08e1f159e12747b88ab90be216542c985bb01ae0d5452f82130816103441f88811c41387e10e835501ae3dcc70f8ab89ee718f42dc4f718c7a3bea7b7c08707960f1c51687331cb2166457189f112d22b143058f6f1ed62064567875d043a38d408887bb0dbe21442b686c51182121a7b7c0871b260ea41e583c7145a0e3c3998e590b3227c44b48ac5065e3da4567821d06aa3a34307885100da21a446b80eb001a16542fb853f09e13a367468d5b0a2e39fa7b4c60b1e733dac5714d93879628b41c787331cb227c44d88969158a364c3478c7b0d1a075454d8f2305de0bac1708e9d04de1d74107821d159e127437b4d93958a0f2c1e38a2d071e1ccc72c8ae30b3227c44b4832f0c163da430788511dea23045ce8acf043a0d5406b8d9310321d743dd856d1a35364e2cc8a2d13e226c44b48ac505de364c57a81ab1e721a4c02687b51a35364e08e85431b26174c2dc4f6d836a03327b4c60b07960f1c72c8ae30b3227c44b48d5b0a2e04447b58ace8407080c14b4f658bd60eba14acd73113a0f3419782949ec71d943dd4f33871a309a14acb531e660a527acc49d0b753d1e18787670f793cfe015802d06ad3cd62b384c89e4702bc6ec4f179ae6087478ac9090ed93c0646484b09deb0e344208ef49dfb075458c4ef18ada38ea436c86d0c013b9e24e8739174b1dcc377498f85921d4a043c98f010e28a45d28ee38702296a760cf0b10452e965608ba51d5a2a9a5d2cac114523c047788ab4931f021c5d2895113b228841c7898f0bce3b0454f8ee30826104476e4ec18b320e3c2f38f22974b2e946f3c38f1bcd2e960438ee71e8e25e449889b90bce2e944118b9f0cd236a47604ee7810e3ab47738efd1de23c5c54e4efd9e6a3ab477e4ee7810e3cfc3318f011dce3c52780c5991dfa3c0279fc59910463bf479f4f2b8dee264c3ac4f0993261bc2774ce6f0b3615ac3464edb88e6392275cc5ab0b4e187c7374dfb8d1e1a340d481d90ad637ea746c51b1ab5021e0438a2115820e3c1978a53081e0dd4727c24b157904461c78e870e5a39fc1e38c46810f0e9c0888dc5022236bc0438a5c93af01342654087822236bc0438a1490db071c3034087810e044400489d710da393a710cdd91c41393e00481111c9d3a0e34985130d1d275e4eb8e4e9cf31cdc0268f589c2f0f1c7b549d7871e21045b28e59103e208c3d887330f3a1e5c41a89d70c7a39e401d803f1c2e09c410e8e829cf318f467e8e13108210442098f5b1bb22c5c346850b0a2e146c71d8e7f1d0639e45484e838ba63bec563486d9b5e0e3c4c08b651cb2384c43649d79342384c20884131bb23d6c3468b170c16183c28b850b0a36253c4eb8e7f16f23dac5574e79939e2de47b54e4f9b5e399a5adc19101a2040a436c81f0f3a208c208841316b6214c5f488831ed90446004811115be3c2c4108a8510522b64366c79715a5044674686cd072221045b286670cd2198c32f8087065e00241d38111137225e450f863d10b2180c2e98153143621b441083b3075e0ad417483c715ea024440c8a19162e22943ae88290ace0c4451387310f8521b64bc89b90cce19a4208881d012228644528829144e15b439884b58f761f0415e831082231b343318087001239640888821096a29ec4148ab310c31e5c55844b5872221045b2865f065e0e9c31e88590c06054c1d983af078e206425a80ab015204c42e9834f139a1cdc76144b585d2199c33486630b32174c25a87331c2e2bd444b82970016) (ReplayFast.packedGroup 6 0x2b4c72bc79d0f2e392c1978b630822103c1e68733196e20045f487650f6e214471788910076395a7cfc61b0c3a38ba7bfcf4313a13a2e5a982131c963dfc12b888f065e0f341a98cb717d23a2a7bfc0a9015a27a439982729d8b0e3c758c3cd065e0d4c06b880a9cb7182c65b4e4783d61aea71bc5490b11382e268846b0945380631985b89be7042c41e4c1b92ae2c4a47bc8f7143223dc5158ee9105624cc4dd8b139c0219347d048f79f06382c7bf8ee91d8a23dc6f98ade91ef3ba4723865f11ee258c4f58ee318362a9c71b8acb152e1cd44f5896316262ad4336866b13d226a44b08e5b15ea3d6c7bb4e5b9c963a4c7c88b169837191c2e88e5b18361aec35b8ea50b6a07ac08185250042128a589c6371c0123de1c787331f623eb47d38fa91d622c4c7cf882115fe104c5278e59071e0cbc5b186831d2623dc09285410992120c52a4f9f871e3ac43998fad1f4e3ea472c832f16c61a0c40e85451f3e19b47d58fa49f3f3ac432f832f1f3e255c4a5894f090618dc755875d1cfd3eb601d803f133a08741384fa5871e1ccc7d38e59065e2d8c55089911d0e2bd41e58b170ec2120473f4f9f9d620e3c32f8fb31f3e3e945574f9f8cbe3eb47cf4fb39f5a3e7c54e4b13865e2d8c4c68a91151608747c8835511aa2c4c3fc4eb1871e3ac27d8c65f1f5a261a7d7c0af015a1f027d6c0b3016e2cec35e4fab9d2623da7d4c4111eed396e2e88e5b18362dee3c78b7a9f4f3b0c10e89dc9f4b087474384830e5e0f1c73f860b0eba205a7d1c1a903b53e760cb86c09cb7191c72d4e479dd2391c4118daf103e1e5c3ce89e31f3a261c2e88fa29f3b31cc4c38f9d1f4739641c7832f16c61ccc5278e9314aa08747c88ec31bb72c5c6ed4eb18c8e3ac27cec5991f3238324c3c6cf130e3a8601a80371d421bda639cc731f393e6601980371296191c2df4c73816602dc63986c09d8b0cbc56c8adb152a0e3c7c7865f1f322b2410e83551d8a17642e88a0b01ca2a92762c38f065e08741aa80d70e6e257c4f389e512ba26947cf8ab31d4a2a943978b4d0c2a2c4e36286c716253a9632385b89c17382c7c14e5195063a9440f4e0b9efe3ba4728865f1d8a382c4b189eb1f462b7a7cfc637084938de4f58963130d382e705838f1cb20cbc5b18733097e3ba471b8e931f3e3e9410e8f911d860d5458b80e511aa21243fc80510d8a1b1c138803f16253e9632f895713be3e8e2eb8c1b1f4338045a483f51a213e7e774865f0bae3e747cf8035006e39227cfc9871dd13e7605980b70d7d38de1c7865f1c6e3a1c1e38f8113a6252c2eb8c1b16913e0632388149c6f3e0471b8aa09f033e044e9894b130d3b1656c8adb071e25744d284bf065e39647628aa51f322b2410e872d06aa039446a80df107a212445080511f3709d413882df06253e664af89e7130d3b163238f81083a2b242398c6315a139467bf8f8f1ca23ba41d38ec51b893e5e31b86730d753e562b78f9380da2382589c32f1c963a4c1aa8b1318613e4624287611cfd3b16197838f0e662d8c4118daf103e1e5c3ce8f91149e3e4c52a821d1d860d5446a80df1d8a20f47ad4f9392b6278c4c3cb5f07ee261a7c8c5dd0c8e3bec758ce371d623a1a7c7c823081e29627c6c1e308a123de4298af511ee19bc2c68b171f1711fc30a85a29f1304942a084cc9f0f146471d4f7f9dd23dfc7c14f85871e2a127c1ca831b723a944104f818bae191c77d4f7f90563df656d8e0b9d7a382c4104f7b8bba18cc77d4f799d4a2a0a7bbc79f10413dd67af8f6f18623dc631287650ffd3dbe3138f6987a2200a77ec56d18f6341c34986271df93d866388d0718613d7e1e78f558ece20027a6c2c110013ce6139827105720c4a798c9150f493cbe09182729e130cd41bb8dff0b2202ec0618f5f0b493ba60048a431bd200245098a471eaa3d345174ebb8d96091c3834eb99e121d4a751c5b51d1b11b428f84a29bf335f458b821b1a3536ae30181a796b616f2004c087145a00240d38ae0901732dc30585b8834f32dc562838f1d5a184479881a68223212c4284009810e28b44f889b112d22b14570838f02222aac0048df9159d19c634681ad0d2900260438ae300123a3433847719b563ae2338c08715c604444058ac5145a2b845558f671cb20cbc00488351d76182c4048a2d15ba1ccc1c786cf145a27c44b48ea30ce21fe42d1845f08e61bdc4c987530f2a3a5c4288d7311822424244877118813a5e2b585190f7519c607289f1136225a43f9858d0b1e3ba4338856d0ad63a5c56b46718d2a06b40ec887d11e619c42a085451de31c1456b4ee9842639bc713856b10fa3ba2751c3550b56083c7514ebb95c628b456e87331ece1dec1c789f313e226c44b4896b065e3dac1e38b7906a20d4c285820f01be39bc77c86f70ff21194239849b0b463aec54d4ee98d2a06b40ec480b810e0024746880a9d731bdc37887cd0e722bcc2504b9d8b1a168a405cac5145a2b845558b9d1ece39641c789f312d60cbc1d3883515ba3ae4305860d1ed62ae440583f516f213fc3ac87510c02181c17f81c70cfa006c1574eb993e225a46fd868f0d1a15ac421888303b206ac1bb8a5e973b3d9c1c789f1136225a419780e51e660d541e38eb9151220a456e8ee9173a30a2088c08715c600240888e8d90522a22088c111010e)) (q (ReplayFast.packedGroup 6 0xd940ce807c919f276c00d801912e1119e3fc85f10bea119c335850f119d2c2610b8b089ecb0f4c7a1c76b10013cfe36383310ff13bfe36187110f2e3bfc3824f0f80823cfa77fc797103e1504787804110423bfc0dc87110d861d7c7d78845119a1b742a0845909613cfe58b8eb09e5317442da4f0f8f2e1c44361875f0f76130436e4eff85d62ec2771c7f906ee0dd4364810b021a2bea76ec399170d3b160e1811a9d631504743c1b915e939e61bb82eb06f1395e06c833306a52e462dc85bb03422e425a2cdd7168938b639e8c1780aa139a41ec6e90dd614c2405c49908390a5641e840f11ee3ba44058c17052a296c1e686831c9639644aa899d13ba395c7c78e2d1cf10a561d387fb07fe20b4207829514b5237e00d801d00890a561e6841108260cbc65b8f3f11be39e475886170bc60a544e68edc9cf317642e88a0091bf0f34400875d065e3cfc72c838f0d06309c46f85850bba1ce43f389d113221e5472b881e982f20f41e6840f1d0e305c2078a54982f103c52d883d1016103c7628c171cf13b1641e840f1d8a293a72dc1eb02a1305e1d387fb182e0ffa60dc66b1789237e46f8e591292306a405c83d079a0cbc774880b1cb63ccc2078a5b0822103c2098eb10bc639e2758ccb70c2e0cbc1e68f3f136a3b7272dc83d079a103c72d8a551d0f392c52d4e5b9016103c52d883d081e396c73cca4d052b0e3c1e68411065e1cdc72c8f67196e3cfc1a986170c52168465082949cb720f420884131cb63d0c4a089c91db9396e41e8c179dd223dc4168c730b0a0f3465b88010c161d7436081eb00ae305a6c0c32f1e65202e7748d811015392e1c78e869c5b0f341c685d11d61360620785d1149d237e1c686cf079a1ec41978e59196e200479f88410a363604026873711be207c7c48737065e0f341a980d7196e200428d860b1e7e39642de8eff08e638bc02084ca91bf1cdc0268e790eda242446188df0ae6122a6c0c9cd131a2a4c7178ee31789202e41e83cd11ee1ec44058f85139225047438cb71002392c7d2480b91ee3ba4416883d079a103c204880b1b0229547168e869b0320f472d83cd071a3604758ce87154136061978d80901723dc774882d107a103c204880b149e3ac4716c37f071e113c0f58a0c983f00cc01b85be97fb15f45fe4c17905a31cc2c2873909d21b043f887e70de215640f1831f064a006c11d480b9dd223dc1c6883d079a0cbc3418b531e7e392c1a9820f01ae305c4058c1b871a2a9c4e889911516395c40f8cb71e5239e47cf4c178e722dd24a7c4730b6920f620788f71dd2305c41e8a5d18360f1c197838f1d0e0d4c60f80e5129e1764503494f871e0cbc1e38353183e03944a785d913f9253e3c2838f065e0f1c1a980df1ece0d441098b631cb2209c208841307ea20443058637101e34444908929129e38b43358534994302bc05484cf1399307e1e3838f1d0e307c2e88aa0983f3c3c323864b0c6e203c4a58ca0907b103c52e8c1b183e1ec420784111cb220f441384091dea1aac31b864d101e3d944a18b489ecb18dc407882708a20c946888fb112ad307e4138f651286272c60f8a789ecb209c2048ef50c8e1aac31b880f129611441928d10982f23dc7748f65182e2b7c60dca85104e27ac4b18b12982f103c60d8a5d065e0e3c1e38c271d0e103c60b882718e629fc4ab8a0707ea3eb40f58d111f67160c3604c17904e31cc20783a70f0a3c3c325863703423eb41fe82c905a63a243ac87530aaa11b460b4fad92762de2787c7851895306e1c7840f18363a1c52e8fb114a9306e2078a5d0f62103c20883c9183620f61c7832f0d9e08743968b6306aa3eb406f88d5107a1fe444788a10d8e1b0c7874c1b904e31cc7d88c1b14fd3ec6413878510253eae2c685f09ecb23dc7b2896313d62b7c5538b8b15093e0606781029ecb23dc7748f651552209c53c894b13a62c4a7b2c38f1eca3a1c7c08ebc9ecb103c1e38f649f03209c3238f9918e620445c5878514fd3d967b28a5c9eff0c943f64f65904e3e02759c21d1d653cb60f5844e9e1f095c189826e9deb209c40a48178eea205a759cf0f06a923de77488f70bd6289c7598ef5104625e449889b9079a0cbc65b8f5f0c5218ac58b83af1f522e7c0d98af49deb24c44dc86831dea208a790c72514453c7e0fd82229deb0f341978cb710023d7c78f83af0eca06044774ee581ca04b2771c8ef0cd638ba5ccc2cf065517ae47b8ee917323eac2f58ee31dea3b9478fc3cd065e3d9465b4ee59f5617ac4f489a912c21a0c79683cd065e0ebc7d48b9f03663b9277acfab0bd63c2a764c75f0f7517ae1e6832f071e1ccc65b88011ebe0d447d4875d0eca084c2f58e8b875a33d441045eb97d20cbc1e68f3f103a3ebc6188295112a17ac7644e57996e0f34400851b071e2fa420984111c5e19ac76e8f20973323dc7748f1f1f56208c72b8ef5173227a44d48e8b1eb53bd61e6832f154e3ccc2ec8a0c9d1727a44b083cd0bbe283477a87651001395e1e6832f071e3a1c65b88231b5e207c7d4860b08261e5c72b89dd1d163bfc7bf4fab879a2b644ae89e5071e3a1c72c8cb710023e965f48fa18a363c566b98f149f1f10442098e591ece3b7430b8e2c9e3f23dc7c78823081e3c7c19783cd06a6035c208840f0826207c3cb8fa11d16202c7bf4fa18f2e) (ReplayFast.packedGroup 6 0x3f3c61380e50ce60f1c1e983550c0630c4428816f1116088c0fa81fb06ea1fe420482f1077a14cc8124947870a35344a3832d1eca17444a5862b1aca17644974c1f9a9a251c3058385065a005c00a80131cb6245c6d18c1f12be3e644ab8f65205235964948921004e18a40728355090630c410b8e270b4d307e19683851f9e368c30589291242009c7aa8c1f129618a46138b170ffa35943ce90029eab0f4c7aa4fcf882e04341bb4d658e6224a44908027103e20843dd81b9082a158c2b48b189a9b005c00a80131a9a009470c85d71aca1cf47e84d65806e00c400b8015002600d4275855f12223bfc3cb871912ae35943dd4e5b873a396a70ccff712a5353630580370066005c00a80130e7e35344a9862112f6174c2db4d4d806e00c42c285d709d524ce03a82e5074e25ac49d8031002e005400980351a9a0c9c4998953105a386448d873f051634dc1818260926735341c2832d1252248401388030ffe36a4698859f07a61d7449989570ed240026a6c037002e00540098035004a32c44ab8d4d0ffd386670c89571f331dcc4994e19870a0cb44948017002a009c009872b10061ffc7b283d50eba1da46188b171ff61fb42af89110d861fe470c8355042e1b6c26489291242009c25784ad1072031c1bb8e79201138663618895065a248401380c1069e1b8423b8839049e08141ba82e7053124ce01b80350e761be203ac26312760b944b58017002a004c4b383e300ea245c499895f17ef20a463a49338026005400b896707c60e9c499895317ee38644bd4f09806e00cc7fa4e298cc6208c2f8840902a60efa70cc0370066005c00a801319fa16ec305863d11fa198c63d900e97ef0e141968929004e03946138355057e2fdc70c86230c3e24fa70ccd31057e167c17888471156314c0eb83d898a71a54098856d00a50bc64948921004e389c58a81f503ee10546c58d4f05e124ce0098015002e259c415893297ef039449480271852169c0c68517127f0f6442188ae9267005c00a801318a6205447e860b0c8e38a44a54075873a24cc17283e312760e141968033006200d403a8147029a24fc18d844916be2fdc14685db0e812fde00a8260927f005417283e3127600c401a828704860dd420483bd05f60982499c2e507c600c400a8035064e04f4143841f04c104f64148bf680eb0e74499895305ca0f8c49d8385065a01d401b8031002e0054009803502120ddc1bc840904860efc1de828703860bcc1938175014a009433e85050c02182c49f81d1027a1a542af856d123612e4271493f806600c42e281509267176472d42e5927624fc1728933125e25ac00b8015002624ac4b3901712320e1470c8f0912a607ac00a8013002e405c48c8385081e0cd4019803106ee04242ec81489e13103c4948921004e34b44108b9f1e11386600a8013002e405c48c838512d6103c19a8033006225ec6c68087073a0ddc08485d5029936360098017002a25ec2ef8f989267005c00a801312ce24cc4bd8d8d12a6191c67e493392d6004c00a801712ce24ac1c590171232103c19a8037006a03941ba8e191266255c3c286f912221cec7e74e19802e0054009896b081e00945b9895a92670d541218929124200c400b8015004e004c01a81f5043e0874499832705161c3c39f89471222120c36185a70b561b747498e271c3136364b580370066005c00a80131b5e198c81142e5927e0b944b1893b203e24dc4b58d8d081e0cd44948921104236bc5cf837706ea353c0db8091113a409a815c6290ffd409e19a840f1eba00cc00b8015002600d41b28367072e0f1c48083ad048a0a5a80fc68312d6407c8135029983e25ea813c3cd081e0cd44948921004e200465b8f5d104236bc5cf8f4517d2146c47188ee9cb700cc0188e5aa03f0e144b142e5927e005c00a801312a60b9480f891885cb25ac49f893b081e0cd449489210066009c01a836506ce0dfc1e388031ede3d741d68d31173e0dd43128c3105ca2c52812c2ab0149408e7fa88fca0431b2c3fc501f802e00540098ead196e25ec3058cfca03b0cd41bc501b908622bc1eb501987c60ef280bc033006a0fcc1b34d8d86fe0e146c68936a02b0f741de501385f20caa696c4131a5940461c88c2697871e745e1500f8ba6246a806c79d0cce207a805c2171d99402620b8af4a00f0f3440050058e9a0f02801cd4f15e9400658b8fff95ea3ff620a8d4f10413fee4948017002a009c00987951042207c48884151e1e1c4c5da4ff985561d4a7fbc017002a004c305862119fa25ea7fac63d0b793fce36887fe9fe3166c3fc4fef8ff23fb636a85a69fd739fc10e8fe98b420d52368c7f90da2168a7f3c3550db616aa7f2c5711fc7075c34a4fe18e5a087436f4fdf839a071c1e04fdd8392051a7edce27110e08827ecc6c50d8e20e27ebc21d06a93f5605084bc9fa71fcc2d34fd192ae3bfc4884fcf849624027e6c2ef16313f2e242847d16153f262a986069f8f17442dc4fc58efe1df403e4fc381fe0d8a7e0c3f907f601f25a7c81310220fe41fd8b4e97df204c40886f103422fba7dfc3eb07da344c03e852d10213ef60b486069f771dcc3f34fb981ca169a7dbc19507853ed61df82c907893ec60da88b69f5b06ec35c4fa5846e1bc26fcc56f1bf2236a7c7c7f506a13e160e081ec9ecf08dc3bf877d06c2))) (q (q (ReplayFast.packedGroup 6 0x37be2fb85ef036206046f75057902a20441f68bb8a0ab16343fc505396060fec40a50518b7a1bb41b3504f8b0a177435b4c4d8ed23132826c3cd07a610644598c30a097341c346868f0ac2061458c50499ede18947af8d98a08f270c00d8019003a25ca822c829064e1fc2821c6331f8d41062c2882d0d8140fe017802d0dc940f65a88337107d3f267e48602a07726dc00d801d0032245a81cc32d19d540de0ce8102969f136460a401380262d3a7dfc0131f7d2d160098b449f83004c7e048df8026237a5bdc01316f53f160098fc49693004c5a44e0d802638327b3c0131ecd2fbe0098bee9723004c5c844258026109276bc0131dad0eae00983aa9d2b004c74a4dc980263722729c0131ca5370e0098dc29bbb004c6ee409b8026026a6e0c0131b8102660098098808b004c022409d80260272023c013008d01260098048917f004c45f4d35802634d2689c0131a252f260098bc89a23004c6884d278026349a67fc01319fd342e0098d0a9773004c5dc4b8b80262e2a607c013181d2de60098b789823004c6084b1f80262c7a5a1c013168501f6009807c9637004c58d4b0380262c0a58ec013163940d60d08195078136463fc87ff1b52117431286211b2140ce29684a2a063128c2de502d8a3e142280bc19302e5403e16487589727004c04d8973172623fc8079017205240b22d7c19f0caa16cc2d784e2a05b247c3a9879515fd40a616382aea02f0fcc80b83609727405c48f902d004a0fcc5c383630026026447c900f1032067c5c9840920652e4e0098b93077a05d41638b1ea02f40a44158971123e40b401283f3073210bc4b9901711fe40c48078818a063004c5c9809911f240c40ca8175077a2c7c1638366a0672dcc4885031802602640cf81050c7a23f40ba8663172636bc47f502f832e1142816c82920530fcc8078812a04f066c0f7502587e620a45af5023870a0cb41a84cfb872e33ea743c5391d0d403e00988f916061d743bd87830eea00944bb891f201e24aa80fc19f06c5403e4b989050e4a403c47f901795fe1e5c488500f87f6403c1cb823d06ce067c0c88815085e2e4a807c905170e083c5a589109627004c58941fd83fa0952584c48508fa2c22800c6c320064004804900ea0032d2c4c59000a01f399457a826f057a2c5a804c2490dc61c1a589c82b1625400e10d9001842a2c2a7fdc21706620d527fbc04d1c76258c2654ff58f921af2750c04d1d413fae33688229fa30f5407083589f333bfc0124f3b8c2e168a784c44f08961f8c4174ef788ee1b143704ea1895a132a72dc7f71851386631088029b1b18046b2c55b0ea1096e0d581ad104501d612d830300e93536072894299fb1dcc37c4c7586661fe260fc1e30d712d4619c896b8b221fe24b1c5370ae5257e34a85390ae1256e2418fd31859255e1f4836692a711f42d149478c2e200a4a1c58d0c2e1692009c013128524ee2b687c0926f0f1c1df492f8baa16ea494cb9f1bfd24862e484e291d72144318c88b04450b962a0870480eb0bec3a9403585561d6a019c305084d00c610c8ef6804f208c5cf826c8027004c4b1401781ca2d42009c2e5006600d4009893707ba0d9a00acecd15e9004e49d896b05ca005c00a801300ea240401889570c62009c4b348bd878e00de3058802804f256c1c288bd065a24a401b8017002a009c009803504960dd420a86f70eba1dcc3ff8801004a0f541e987970f76207c38585131e1d22f601b80351e7518c600b8015002624040188ea112ad00c61d38017002a004c018896707c6248447588d9115621f40098015002e259c10e872d070a0cb41aa835103120f6403582bb058609d47f08e7f0d8a24cc4978953117a374424184c703b21a5434986630c6122f645e884700a20394243492f802e00540098683105631d401287c3024a131c2b749218026005400b8967043a0e1419689291242009c1aa83511266251c497895f1fc21fcc36386c5107202f406f80bb12f6363473c8f0912a62c5447e8663160b207c29f85f692bf06240098015002e259c49480270eba0b0c1ec88b11ae61d844af894b9052204a4a3c385065a0874396835506a2062449988751252248400b8015004e004c07280d912f6056c784894711fa1fcc2c98cfd1fc21b8441c860b0c8e0b0c28c8245040a254c2cf8b1706ea0b9c57a4031843a1cb41c2832d074e24a40138f6506aa0d441ea8467162e30c442888a110ea2304499803101ca03640ad89470fe63f84370875f08ba121c6e88d8b062524ce20b8377036e208a233c7691cfe029628b87fe80630e1410e832d0e5a0d441ea8355074e21d401880a505e302f40ad40a5870a3d94013832d06a20f5449487ff0ed221444348355124202944a982f101d602ec73c8ede814b0294178c8d50da102964978929006e00cc00b8015004e004c4bd80eb0bbe030423388fd0c6616da018c92f070a0874196872d06a20f541e383551eca24a449080330062005c00a802700261ff47f08feb1cfe1b1c362897b0a2e20e458b80bb06ee39e42048f0715ea0ef41df89530a660aac0f585df014a070c0a4407580ea24cc1788e18928f0cb449080270ff23cfc362883902162c12178c9330c1633f449d896b00ea24cc1728c1f128e0e143058263065a24a400b8015004e004c4a586290c2e18ac47e85d9122e) (ReplayFast.packedGroup 6 0x10bc4f383610e4a083c87e50f993960fcc87c50ff93960fcc59d89eb016a02cc1cc84551052279c3928361041e311c87ecb4b13c543ee1cc8fc29187272c1f990f7167642bc4f390fb0616276c4f585990e4a278c36187971696260c38387bd0f7638d422c82df05720994188856d090e230c45250fb93d6272c59d90af13ce1c941f990f721ea1b7287ccb3b103143de59d8c46a1eb1b0c4f150f38042040a878c6210ffd43be18589db012a024c04b865f0cc638248708602a1db146c28a8694a1d731443d24f0d8cce3c32874c20f0e5d438628390e0a1cf1b0c38350e58ec630c2871c291051e081c12050e1812601bc870801f055a05ca870c09500e223e40b882aea1bf11bc25e50dd8f3e1f0286dc261050d322e3ae8b3298e7035c1a980ff137d203e2f48352861731cc4e5882d13ce203c18589d3016e02cc2e88c8b0d71436630e861b162d435e15790bd8f5e1d4a66ac01f02e531ce18589d30ba231ca407c30b13a618cc407430b99aa0c2c05b80b3012a024c04b858d167638242ec90ba99ab0c2c2ec8cd49cdb02dc05a80b30ffe200c3ae83c70fda41942284cd5a1ae272c4f9830b19aa27bc05b80b301620254049809718e620b44f38b3b0d7242f44e1865f1c12185c2d280d702a225bc05380950126249c04b837f07323d04196893310063d542f7881f21260f5473650d799aa27bc31487ff19aa27bc4e5830b0eca279c41685d918e543563158802a1a718a423f85a2a19f05440a780cf020d432637786f704fe1d1a860c5ef0ffe13b43ae8750a16f1dcc4ef50b59fe61222832c40919cd417e3cf884e9f9b03941ac4cd38ece2004667c2bb0f792fee11883668a1b1e8c410430b93d626dc185850d13bd2c8e3af909e8a1b33544f7896f014e02540498927012e143432f867313e6382430b858d0b4a168c40f847d20bd14368698b3b19aa27bc05b80b30d72175c4e7850d0ebe2fea286c4830e5630b44ad88010ffe1b9436286c70c520afc591430b936e2cec66a89ef12de02dc05980a7012a024c49380970616175c35c865f0ce627cc70486170b1a169407185a3128e1ffc7d585ef103e208c2868fcc861726dc66790c921a643044e5882d13ce273c0498095012e433c86a89f319aa27bc6698f410616200440187650c564192185ccd513de3d540728093012a025c7048b3b12de029c49383d5079a271c301860102e242d418587fd0eca16946188e270a0e42da85ac81f0f2a1d4c28390b499a7024c04a80971c12166466950d599aa27bc2c686170b4a03944df85a3128e1ffc239847f08ea0b0c37786f716461c3c107823713760134138820103fe1fe2867ccd513de25bc05380950126249c04b865f0ce6433c4f950d3967633544f7896f016e02cc05380950126249c04b8c730d7a175c32f867313e6273c867ce090c2e16342d280e30b46251c3ff8fab0bde207c411847f1f9b0b0c0d8853f1f99333e59d8cd513de02dc05980950126025c1e38ccf0d7a19cc4a38e08999f0f1c86089b7167633544f78599016e02cc04a809300e201bc04b8ccf219e251c4018e090c5618a433986b90bae273c83289bf19a6279c41684030c062f840b889e3138626ec1d28d0b0e3e013412590d1841e09c2669cb3b00e61ec430085070942334a832c96f014e249c8328bd2a19f0f1c66a880113dd333e66789b6a18343043b989e6a1831d7486090cd93c6320c4f950cb820a0d9a864c9b706fe0e441c989bf16e226ea860c9f3061702cc59d80b70cbe1ae42eb89cf0e62431c66a89ef0d061ffc31586170c52430418550c78a7215143dd50c18372208484ec79713c50c2e4b780a7124e19bc47a88fb162e2114185879f0f79335666a909ca17f3fb464050b98a0e180284ec9eb217e1d7485c8c732182277c2ec85d10bae26dc4e989cf12b6039484e89bea18b1e7c57a50c380a604c2860c77b217f42e440850bd816e02cc85dc6730d7142e631b880ea16f07cc47c50b5855a23e2613c72b16992f4e1c88c2701ca2f4a859c58d1c8542c60ea868ea15f20a45e34c4b8eea312a856c171078542ae43480e8a15302d40588095138609841c483851376272c67d89bea14f249c053885112de429c123883e9aaf0f546ab8358a14f25bc053892710a230c441f88950662429614c8204a14716f406886029f273e4c2b850a191b615c284fc6170ffd42765e389caa1371c6c620509982e2181a84bc32d1385425630585a49d9f0cc47675093882a1e7c4124bf397e61ffa848c77b13dd423e1c9804d025942363018e08a11703fc2dc50898dc21fd41aa50878122224c1294d23816a02cc69150858efa12543a8855908e1420e19387e8a1030fdc581507f87d20ef283ec19f182a0084082507b855a1d62839c36506c20674839507986c241de1f283e700f941d61b283610de21bd40ce852d20e70b5c03e50719ece1bc2837c6110cc617ca836c2ab077a0c143a94f7785c23dda835c7ff10061d941e88c30a0d30efc1e281a1059201f2833c3e102d2068a832c4750b420d641a982c103f20ccc58550638a5e068403e4cc78b26331a830c18f02e9417e2f78fab104614fc0d880bd02fa0bbc429885d15ea21ec41f8ebf02b6417619d87f8a0b7198c62c85a3090a120c7d588230b3e1a340d882ef1aa9415e82b864d1a222ee482cc3eb1025)) (q (ReplayFast.packedGroup 6 0x3941c18352987727ac1858ca313c6025c04a809318763d044db89db13e620041e98d831957199c5e24ca3a1c2328c00489df21c23ec411590a9041e025c04a809318763d044e18cab13953ec604b8095012630ec7a089e30616276c870800913be25bc05a80b1014e43fc06b8ca305220a1c387873b0e7a090c4f389cf138615b419683850f760d4c1bc8375079a3ec287fd0e1194602cc05885d502a143f607f90f987360d9261dc00913be438411b8801078e30ec1b0508d8616276c04a8093012e197c3318b3b211943de11b90f5872e0d82870c9bb21c2278c39089eaa1c326ec18589db014e249c4f589e31386092c1c490f50e121c2c40087ff0fea429c312862706f20dd458b81b521c227ca87ac30b13b6270c1c4824b12de029c49389f30ffe34c440086250c4e429c58b90e1103e208420a8eb0a1c325bc05387a30f422bd2853c2bf057609ba84bcea704d2133a837c2090479002600489f2975b2eb4271503189063ffe10785ab01ae0da27b9c30b13b6182c31089d301fe16f27a1c2ad0ea53ace69f84549be703fc1b34d69803e041a674c75f192931ce6b485a298a7008c2534c39865a0de261ac10d025d230e36381f50dbd00264f58c3513c6025c04a809311863d041858c390012271c4dd89cb192a1d7462989ef16760f8c40c4c5398a6025c04a809311863d0461c89bb192a087479b85190d8631cc4db830b13b625bc05389271b523d9477f8f3f0ff230c403683331072238422c8ef70e0a1e84715857103aa19a43494c53812e025404988c31e8230e44dd8c95043a27ac79b851918e626dc1c886c320120c2c00487f708ba0d441aa82c301c203648534c39938627ac6298097012a024c4618f41065e278c36187f90616276c6748c73136e0e444208d2d12de029c2078daf15fe0ddc6f286631a9e30e457a845d10ee225c37081af1e260eca674c30b19d2276a629c30b13b6271c6298ce98cce2f144f14c5393d6025c04a809311863d0418589db18e626dc62989ef1eca36a405389271b061da458b8ce9138537663d1882105d6439a674c39112de029c6744d838616276c6d4839112de029c49387ff0c4a2c5c4e18ce9865a3f3c7ff4c5384c6025c04a809311863d044f58c73136e0e4418589db13961b3c05a80b316760f8c4e1832d1f9e33a46c184511052279c62980d701ca03644e990f71b5a37643de8df3043e0aec1a84dd9812e025404988c31e820cb44f58c73136e0e447e7896f014e249c6a78af50b7a3afc65f4c53812e025404988c31e820cb44f58c73136e0e447e7830b13b625bc053892706aa0d4c10f90f71b5a37cc3de87c31a9e376442e8185031a212c6294df392de029c6c58d1c9b5b15943ce87ba9b072cec4e5842f102933a604b809501263d041f189c3065a2cec05a80b3016201c40378073089610241ba8243050e083c120892306aa320400f80230786035c4e981751ee6174c8184c739396025c04a809311863d04639909713a604744f5830b13b625bc053892713860e146988ce9073a26ec10e835501ce037c46a87f91d7e21bc43f810f03b239e45d58af499d327ac04b80950126230c7a083851396425c05a80b3016232ac107821d13760a1c121837506f21024084844b1b06051a639c5d518e532ae19680b5016602c48118355078e035c2258bf9028d31ce04b80950126230c7a089eb13962cec67489c3065a31cc1ce8eb3137531ce05a80b30162053c0a8810918e632ac1bb48c39186270a68fc3cf1e85230e4f588c3186b1c4c4f148c39396230c3ca8df310422bfc4dd8409138e0e5c69148c38616276c4e58dad13a6024c04a8097118627bc68f86111c12182c657875d186a18042e085b521ea32fa61ac30b13b6230c4f7875d10020f1c6988d1f0c4e18943a6906f0812103c61a506f92de029c4938821173e278c5a587a3057e2c62657c7510ea613b487788231b5e10246574d1f939627ac46189ef0616276c3ff88030eba1d7c3b4876b078e279c736859f1a3e0dfc21783971376270c39690e120de271a870c30b13b634c44b780a7124e3dbc57f83351862353c58a4d1f939636b44e988c313de0c2c4ed80b501660254049806f012e112c204882306c62cec32f866301f2347c70490af82e6180a6d6c9eb0616276c46189ef0c4232c44f3807300de166432e89cb016636b41ee89c31a3e218c4dd872d0ffe1d74837c3bd160213b43a88df38f2a31fc4f144ed82a60c2c4ed80950126025c276906f21c2382268fc30b13b6025404980970812208441187950cbe198c70486030776347c3ff4dad918627bc4e1830b13b6271c6968621139602d4059809501262bfc6d784290cce37cc1bf8dac9be7103c19a830b13b618844b780a7124e1ffc7b78f5d1a9e1da458c48c393962cec1f988190616276c46189d30166272c1f980b5215e112c4e183971376114441489e721fe26dc4b780a700de249c6f990f9043608541b3810501a20efc4e38aff1a5a3ea43ce8ed0a1f327ac4e580b507e602cc85784511052279c392875d21f937ce4e5875d13d60c2c4ed88c313a602cc1f980b5215e112c1bf84511052279c39289c3072e43fc4db86cf12de029c0388927041e08f436f82090fe61fd41de8d31138e2bfc2078fa90f3a0ddc6f98af4a15f27ac4e583f3167643e43ae8bc7215e) (q (ReplayFast.packedGroup 6 0x37ea4f3c7f52079278e1ea904c852b098c14a49df805a400a4edc02d1611274e3908c7c91ef0cfc47b47718ee61dc24e7c03f1cc913d627a9084939702ac66549c792b23952394c7291f21262e38b898a9387156c6df49bb8e6e37424dbc7171ea125be0578e86924f0104758454b8ba23a92101c2b7040513b617d8ec68617154486f4279841240a205bc0d31d8902d623984e08167139c2a584ea8163002400d8019003a2442053c0091a05025e0048bae812b006c74a409384761bda004c00913d501ce1f1881480df1884614400980e6273c00489df00de26ec39e809313a6348c4e34093812e02540498ca71e8230bc4e5800913be01cc4e7806f13761cf405b89ef014e182c058820f09d902c604b80950126329c7a089c3065a00244ef8e1706a1029e4e1800913be01cc4e7873d012e02540498ca71e8202d405880a7041e0a4437a839d08e633e44db40a7812e02540498ca71e820cb403989cf016a02cc053835506a226dc06b83c7073a35ac5fc844a816f0c2c4ed800913be01cc4e7873d012e02540498ca71e8202d405980b1187618843ae80b713860cb449389b7073a0a44147820f04860d5406b82791ad5249e04b80950126329c7a0800913be039464085ab041e11cc37c40b7812e02540498ca7185e3d02037c92712de01bc4f740a7812e02540498ca71e8201c672d8c8080df30ec3ae89c713a6025c04a8093194e3d041c7826300e6273c00489df016e02cc058807100de1bc4377823b08e6007c08380a701ca26dc2ed84e90b9a05224e3c073139e00245df89de92df249c4e5896f016e02d485b88290fe125be4938263194e00244ef8095012e1ebc6918eb8924f025c04a8ca704c6272c03989cf0012277c185873913ce278c4f987af1dd21e5c4e3892713de0f8c59d8f6a924f30ec3ae8b3b2122207a053c097012a024c6538f410616276c4b780a7124e169c2d587f70c3e188c7378354994f329c00489df00e6273c39c89e719be278c4f98797103e348c8704ca793d6272c00489df0616276c05b80b5194e274c7b984731386278c6918fa513761c84125908d0fd640943ca89ef0e0e18843f985a2a11b2cec4f390e12199329e59d8073139e00246ad89de9663103c6f249bf81ae0d8a039c0731395252e06b85aa89db348c37840739a4627cc27689bf211a279c03983f3129501ce4f789f3211a279c88289bb167642344f184ed137e01cc598881f0f2a329a657c25b2095329e65789c296630c2c4ed812518761454004896f014e025404980970cbe19a433186851c12200c30082c321de1db43a9890313861e544278b1480e727ac38f830b13b613b44df8b3108e612fc05980b1012a024c04b8073099238ec25789b70732427470490bd0cbe18042368ca7094142f618589db12de029c40f869318e21e8c12d8ccaa13b198c308868ca11b0c2c4ed84ed137e15b459d908d13de30ec3b287672179423600489df07e63daa276c33f09da348c84e908d13cd42764f7800913be0c2c05b80b510521fc439d8ee9138e0f8c5af508d93e6427469189ef13e62cec40c83e3138e2bfc4e14e6d81b20d52276c30b13b627ac61d896f014e249c4f98da909da279c2b687650ece1cc480690c5186219a458a88f99eee4372276c30b13b627ac4f98c3b0eba0cfc598800913be02dc05a80950126025c8828087138e42343ca9107103e316473687f11676197c70486210dd6180c4e9860109da05c424b825f041a23e2846c33f13d627cc18589db010e271c4dd838f18761d743fd8b31016e02d404b80730fd62cec3a9875115e613b4156850911f2423430188230b96270c06a832d1a62440c06b91098ffa0d4a883cc3b0eba0c2c4ed800913be025404980970f2a1f34410881f18b22cec204865f1c12180487783bd078e1bc410790231385441618589db13e630ec3ae8b310012277c05b80b5012a024c04b873b0fd61e5440f8c591676197c70486010c0611b4378822b11f2270c0b88aff138d438604a809713e61ebc848c75321de1d42598cb311ee700244ef86ef1a47002484889de966300244ef90e113ce1cec4f589bb16620e244e14b31a1c2279c85b800913be278c39d89bb16761c3c59889bf0dee083c88289c3049609c44f98f730fea0dd4204840f1396271c1cc8d229ee700244ef86f704620c2c4ed809500e21c1c3848795098a1d4c3a882af21de1a347b989ef07d23daa882c00913be42dc37b820f136e0134138824b13852cc68708b311385313e00f8102966300244ef89e7216e2cec1968c4f13a61bdc59885bc989f00244ef89e713c61cec4dd824b065a0de41ba81b50616276c4e58c4f13de1884881c30b13b627bc61d89cb08120cfc4b780b3014e249c4f984151b52200c1e382c31e123b7c08e83a2989f20a462789f2a16f002485b50918eba30ec84850ff8fe61692870c9cb21fe1d7487089ef0ece1d9418589db0ada43844f789f3217b1ec459d830b13b602540498097218a197c3318e090c0243bc85e50c58616276c806896f014e249c6388693103e2c5c12d90c4a1c31ec459d8095012e1ebc8705101804205ca87fc30b13b615b459d870f18761eec4f787951396438600489df012a01c43bd87531ed61bdc10483e3055d42a62ed84ea9f63264c3a94d83962e3a1a61dcc3b13a60c2c87889da9947) (ReplayFast.packedGroup 6 0x18fc834819f034230ec4bd84091046199c33491d3104243c440182c312221e8c57a88ad162e0f5c23c832d16422bec1ba51d386fe0e141b18918a39b05a4301865f0cfe172c2e0904700323c6c8e991cd077d474e00c8043078e41dc0cc819d1e8216e40a4832d12f6404481d51d18ed20b0c58c51cf854a472c03e8169171e0aac30486070cbe19fc83491cd98da46328e5c2a505560ab403c84ff239647243a8877d0a5e2c0c303816f02e2463400e80b118763e667cc8904a39713fc152867d23962c948b551cb89fe0a941568b8f0cfa15640b8916b013a14ac23851c980fa13fc6e051c78ea61ddc67f9085a0ee42128e2cad50c2e2ac28e1c07900f61012801c82d2005470638990e6a37f102c2068af4a37b08dc8ddc39706d146e633d8679231b006c8c64fb3905a3eca8dbc5250a561b028dac75f0dbd2c365a68b210b562c342d151b387f21e344094e9f8c7a3a7a8d8c7ed0fce0bcc162873b065146be24684e5235b147423851ab80fa45bc8ba51a98a5645ba600c5851801469e19e87f8a34b08ac5a051a38baa422a8d0c5d51c4a03fc2dc852b1a263f048cfc23306d1467608b88dea33721240274e2581fe24ba0aac1551c493a766d48f551d3946665108733157d465e34e86990b69465618d8286a327141c3a8519196f2206a8c7c2f70fd9463600c801d123d462e1e88d98a313222c42851878a0e443a8c2c7331449258e2658963099d460e03e849f0b69342e685810500ee08f2676c39319d94606166832aa2ff177c88985b8a2fb08c41b2517b847241cc37b51798972173a877c67721dd45de17a832a85970b2c1de517581f60d8a8b9c6170be945c63f187d705b145be1f883ef00f945b61258a54a2d7180c300816922d313fc03e516787d62bda8b2c9fd22c70e2c5254f858d823e1435b5161902620443278fc0a2bf1ccc3dd515d84561bd28adc64919fd456628f8758a2af08a41b050d9902a20443c58fc09f3f3ea486c8f9f22ab1e74335881e9f3f104c7af8f9f162a41aa86ccfa91ebe208c5cf866d162a2bd486c906aa2a70aa400d51518fc21aea8a7c3c3038a05d28a6c3e107be01f28a5c81922930fb48a3c3eb00f9451640a881107da2dea8a1c4730b7d32661b08c9906cd415e4139056a2830ab41064c2390422e7c611513f9606206289ec7ab0f5a006289dd08114461c8456350818e261cb4512400980124202831c00920c541a60049068a0e700248395079801241e282bc00920ad41d600490749627002458940138012004a7dfc0091f7d3f060048fc096f700245bd4fc580123f125a4c009169138360048e0c930f00244c34f6780123d9a5f7c00917dd2e460048b90884b00242124ed780123b5a1d5c009075537260048dc89ca700247294dc38012370a6eec0091bb937060048dc08037002400d40198012006200ec009003934d60048d349a2700246894bc980122f22688c0091a21349e0048d2699ff002467f4bb980122ee25c5c0091715303e0048c0e96f300245bc4c118012304258fc009163d2d1e0048b46968700245a140578012015a02cc00900b101f6004807c9637002458d4b0380122c0a58ec009163944e6161901aa26f163c2c88afaa26b1c4c10f8b4b05860d42899c6c30e261b72898c7750ead44be34c8652a25b002431f863b00f944ae1b2822900892d1607f8b44a2530b4c120512785aa0d9a78dc009003a3c6a892c0d906a541c6004823720e1440e88191238fea0de2727ce4f14a541de0049076968b00247e18365168a4486169911f8342100a88ec0fb22370e641b1511980122c0c3a94ff58f8e3fd2793c009003a3c9a88bc0cf02350a160e682848ac312bc2b084cca22b16e42de85dd0945444e00486450c9201f2888c63b0c0d443e3ac875105fe0aba886c0090036006400e88fea2170bf41575107801219043218fc11691414e004905310214416004849d1df61bbc37a8d450a5e0b5403e510384961c8c38445518aa211bc28450ef801213fc03e863921c3058c30150df8d761af42eb8588a0b73164306858d0f2e416a691c1c31a45437635d87dd0d71433630490c587761d6285ec6c3185942de0cb81eca1230c1417e875299c71cac671508d83122c5a842c169078541361528752a07b1c4c51f4b3b8e7e2cea814c38b145d4096125824f0441400e0f586be85e317d42f781b305e13e4639f87f09ee70a4c16c4f518486439a7a4c32508a93b1e00487e90fce0c942c18d1116f2206a08cc11901313b160e480d49d7315247a44eb1881e0cd41be4e9583c63d02743c7ad147e291c737ceff1481399600486a303d233fc3f640c98192056a72dc75d1849395620484529c2f155c04b4dfb85a60ef26fcc823103e17bc177853f184537465188335145d36fe535821d142d35ae03b865c9a47034c0b94cdb8e4e120c66d48df8012006446f4ca98d8632a268ccd19153e185c5564d03822a041c0a84b0d8b1e085c5864cdf9996182430081950a4e1972665c5490a3a162a653c4010c1218040ca852b0cb9101e0ce84069877002400d801d0032259a617c4e709d214942534bf988e6139a5d7c05505212cee02a828e96130c0c04ac009012927ce68c87fe89671fcc2594295867e0a522f5c2630bd5021e19f80868caf00240c8807c8ca7194c03c865693df02bc6fc49eb9c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d628f3c83323cd47a641991e70f5a44f43d5801b12ed479e4d987ec9b6b4a7c7ea873f00f201ec28f84a5251e181c953886d1b6a007c89e8757055e16e4051831d2452479a6e8c86d09fe027c95a8603039619dc06a8dd123d14ad60b1816d2567374403e529f8e8a134426c929f10da10042dc867f0c06064469185cea563092c8e052af88021d42956cee9103e29d294ecee925394a7e3a284d9254a16e4953850509324a7c954c7ad014d4a7e3a992a922a64aac14f929f18754aae03e82af01ee026a954c10101f201f474c8976a54f180494a8606a54b129c200807900f61804951c6071b6a4a8600f910ea53f0064793910d1e363d04482925d1c954a765358a17245a3cdc536529b8c06493432b80d11ba33a6404c4d019a02374294cc40f149d4a5e10e8a14a52b071c90b4ebd9d7a29ca949c4d909ae1ada948c335081e345c57f8e3f12663d745cf83d11a9e00f458c528f9d1a128c2958600a51b0874522528b8c7a304a943c31f0fd9499e00c8172938718cc60943b79386499c1db528585fa0bdc16c526788da1d648488af3077618240e69266a19b29541c28a3c9aff0a943ac43b7876e43342958d7f1faa270c93f912c99772b3c56e8cbb15c53f5639d873f094535fe6bf90cd1faa12743a34fd58e8635fe1db90cd225a270c6bf86eb1faa0f7c1928d9e9c73297c523832d1c713f561db90cd0c7a35fc24e8633169e20cc94392851faa109a943c0a3244a463a6bfc3b7219a44b42d98b4f138614ac7059287083e10841ef832525160a946bf9222a51744b41ef925721f60b1c1e185fb251302dc2e75287876e14ac25184d71c16433431e8633169e20cc8c79285884e07240e685cea19b0edc5a789c3182630542688739219949fe84882a50ea61d6428287aea19b424493f92850a0a4332942d0910b9e4a0e0e488dea4b32c7c1f58ed693870edc8489259004643144e181cd003949668489259039a10a293fc5f90ea2156c3d74b4f8b5a2d3a92cd25921220edc93f849d0b5a482421481c9250312f42e7527f982a2d3c268842924fb07242e7527b94e232dc521527987122c9a862c0210a0e431293bcee914e949d631c807ca4e719cc936865ca4e3299455588f7146d49be4018a7315522b7c5228a0f065e4042936c19f03420d9a904c0a1241149ae8b791bc885b10b421786bea4d3083404d52678ab600726bfc2a31afe006a932cee914c1498e4828cb100494986543925f94c2200c92ec3cd1465496e5398a5d15aa2b945155259876e49640e685f923fb47f42145259876e14ac705925909b2173c0e49250a4b314ac2548e8d0c7e16b49025255a2de0d8a8c7c305231d48260518428a40b173c6918608a18b43143045203864a4872862c195038a05ca1dbc409240a495486286eb2122480c24b9209076e490404e9252876f4244596916b0c06027415283b70ea60b643e887ae876b3dac1f583ed076a456403e5203a18a424492a92050812480c0e6924124b212449225259a40607348489205081248f43a8855b003a494a901d0c521224954902840921722cb43009203013a247c91e873901622dcc0125257a0ee0d9a862d2572412495492c90912482481420490c5091e4912862ce8d218a181a92cd255240a42e4596916b054a1d4c832891ea4af49549028409080247e484c860124ae1d442ad801d2489495e1828af3013549569049250a4a700649225251a12210a2921c4092485493e02285ce9b0f361c00c5247a47a491c250524d8c02180c7469217249713642dc524994ea291c1978352a4272b2c5708adf24262b4a4d5c4011356181a923c07b221d49165c2891ea487208c48f52418032154c84c523fa2de32728ffca7115c247fc514523d8a3e11b4250523b96e62b6a91cca6d0f2e29ba91bca7315c628ac2f58a44a46b45bc1b3523394e2290c19783aea46335e44964b6596ca24f2917c8330fda1d02916cdbf146148ae52f8385148d48a634d869d0fd9479e91291e6a44f0e6c1b1522589ae14942c35223847e0b62910c01900492bae5758a84a43f30fc52f49ab803a00644d584a6a43b20a43f6521b8326348a90cc20f050d485e06891f4a42b034c05b91f502a1484e77f8ad8a423135c29284a8a41f01e403d8402a41b134423584a4a41708b416c5209839a480a903c2a7041948166c6909100360734848801b24070714301520194e2299480889faa3ff17ac5214e39945a2b84523838f1c7228b28fec3050ea147ee41687eca3f307340e28604a3ef3ba453951f5832205ca6b2c5531ac947ce114820c97b30cbc5ec4d8d8a0a36328f8ce4f144147be5bc8818a3bf477c55051ed885e10ac3f64c939926291a8f5c6e1159d324e5168c93159d47a619491e790661fb28f2c6210b45478e19082d8a3c3206440883e31069477e3108abaa3bb0d841b3839b0209476e28f907aa3b31ffc53c862114f9475e1f6807ca3ab144c47751d382d206741e14ee3803a1e5469391cb054a01f489691cc9d0b3b8c3fc84151d0911e60cf81a10c16006400e904708f2474c47f8335196e25dc48c8363072e24048ea840f2319475600c801d164e244223cd18d032a01e483484090c16006400e87ff1042208c3ae87950cbe1d4428484790c7225c223cd04700ee05e403c801d003200e447688bb074e05a4301860b163e) (ReplayFast.packedGroup 6 0x19cc97c9125a526044a6afd1250a0a357a892c11309361cf489293011d521bac949865f253a48e693b8ee924724ab294ec36106ce0e9407d80f100fa029c14f9268a527126c98084d109b21bac30185cf01a6011490dd15324d144964189292a093454c106431780fa0a7c18b82d8a02f0b3c2024ea99d52044c37584730e1e405c3a390d7093e486c824865f1b8a197c8b783c70bce328497e85b9224a1d4c14982c900fa05e494e92d912d248ac8f4cd0114ea2b745718a4714be47a497780bd06a54a7697d8d01103e4bb494e8a7515ba2b8c52f91e9017a4bba892c65f1a02179c3ca855b260217543d78b0900b20b6c18d828706fe207c976929d14ea2b745718ac5148e297c5088f7501c22d4c89288951e264bba97ecd01078e035c0ce840505921d4c3ca929d25f7207c915529d903e0d4c5235049a2de098c1e386010c0614140a992cd0326485c93384050b720b6c18d82b105921d4c2ea879516120164143837f1a024bb465092fb10064a7440f8a7515ba2b1454d904912754bee5398ae31d7a0eba94ec8011006146c94e882103724a44313866718623c3c4e38b15007e1c2a948ca692522294a94eca7515ba2b1482486850f81486e97c920f897a19cc2e8921aa1af48f425092470ea21d6417f8079003e435c05087aea02f3aa408984d909a24bf4339921a9d53483c08986eb0d9e11cc3878ea90e8e128497d826307fe483c1e39301202e03e487c83650b720dfc2e086031b0e064c16d840305620b243a9879524624b3c6508a7d1002200c28d86271ae62294484876d253a1a14952c3110f81405e80b8fc925494bee1ff920f25f24bec98153058136029a981d2a501f2410a754d20f1062044c37584d909a2127454392932602486c33e865f078e4a942e5801905fe17fc06a819d08063aa453c881f1c322b1290dc6032436173a980c0a1259a4bfe33f8602a52719cc94952fd878e127439e849b22de49c477492371c3229a297dd2f90cee4b3430152f98a0a19d430052a5a4d2454c16492a4a4d31d4c58492690f5d4bde1d692f583620572979c05907420a1a978c7c1057a1eea788c3b11e220eba977cf5f1002200c1d883ad0a3610344218eeea5db2d8c49a4d25832634928f2c01b119e30ec8f2897aa05f067481752eb81ea48d2974c07702ce4a9604d82aea543384c4ec528b889a11441ce8d42a4034804518524d8dc21b743b18fada31208824d7c5a70316168a26dc33514b5044e4d7928b0226136c43684ff1d1a20645bc84d909ae204441a86771f5a180a26dc9af2516044c95292a11032204492683c70d3a197c33a8e0101ae4a9c0ce84ff1d1a01f47e084db059e0b4c164874322321e54584828706fe207c92452a1935e4a2c253840100f201ec30392a102e54a964d7928b02261d04952849925cf20448f78834a5cb033c02252a5a5164a92971c3a513354b863108abca5bb0e5c1b250d782e6454c2ad8604935f26bc4e190d70cee4a3c30184d909ae3eb286bc113135e1c3c96e865f0cea1d0426c8f99138611cc17f84011f3216e486b92df85fe13fc6da8753053e4aaa17fc75105fe1d6296ec9af138618049268400a5b70e141c889f89d0f29ac57f8a54935f26bc33f81130e8226bc909882f1d0d4b6694d879714b236bc537529b94da36bc52b4e878cfa3e6426c929b09320edc239870f1d0e16e489685f9053e1d62743c67d1f324b647434f9980323e6296cc65f053e1d4c86bc795103e32ee5678c4919753e6661d80b100363e648c64e8780fa03f4080819d01ee065c06b90d71a023a1a86bc01b21ad3a1e04d8db505f2371c228820f22ca0d545228e8714794b4e12c820ca587296452092a3870a0d4a94dcc13094e100403c807b254526be08992c30e82329c24c84d92536182c2d9912d25a626bc96bcadb15aa2b8c75e8b72a5ab089c10652d384660d9c91a92d1878e0b243a9879510064b3e5398d1515c54b3604f87af25694a6e30085050b72493494d92cb813e1eba964c3c710062a1a4d7d2c7135e32c453552c794de32dc52052c5853e1d4a961c1130e854b061198360a57f295477f8a58a57b2a0495dca7f150e4ae677f8a82a5670c6c226502786c609fc1b341138226409c39f84a5251e2e2c32f929d9b762a22813c74502264a2c5ef8c1110321f3441392af093226ae7e0926482270edc2398113135614ac5a78c13225a270c7058fd5064a4a748b7902725661f342288c050382173a959d29d1d32026491f82c70ea5409e295916f182644b419289c3076e4acc3e68451089a0e6481352b38a56304c89685b30ea60b1c91a49ab822611cc4d5886d09fe10047468fd509b24acc3e8874f25724a7495b85b8a573078c82052b7820203e48b7807d24160262959c9ab10da3a3426c84ff1faa100423992b50c0616e433b929d020203e495949ab93563f5439f807900f6147c951928ea3d329d45718a4723cf0f341d849aba3ce1e543d687ab231a26ac1b7924ca3cf1d1426b84d902264abc24c87531bdb16e495385051b6a4aac14f82c500324634058910d23f624044958ee9211625cc6ea8dec9b6b454c3a9411388e636d42958c130b6644b44e184a31faa135c8f4809f23ce4adc2fe874f253a4ae404c80d51336044c1d252b9845a097c10652b7a53e02640b686090397072c06a529f8546)) (q (ReplayFast.packedGroup 6 0x25ca631c47325a2147c8a492d10bfe0f1415282ab0e9e01f41f0819d18c6374492051cd82260edc6a591cca3cb4724646918ca39b476c08983b723c9072e968851f25a217fc65e865f078a0a94155807d033a47340e59240a39b24440128c83123d359e37591db02260edc8e691e5055a359c10651e58cbe47942ff83bea39b476c08983b725a2147c2ff8cbd25a217fc8e652d1a5c2181a934d2eb0bfe32f48e6cd8d078a0a9415591cd00f9476e08983b70c02180c8b5851f0a0a0a948ed8fd5077a0a940b78b2d05a649a28edd1db094a044c8b582a50c0605bc3008505076e11cc1de8b2d05a6318c6ee8dc70035318e48c89051222318c48051db822645ac15283b7077a044c30085050c0605bc8b582a50ea62c243758b2d07be476c4bb528d8c02180c28f816900f9479684c91e4a3b70a841064ee3a51a28aa0e0c1c11549129608983b7094a3b8c29585b3225a137e83b84df24ad3b8e08984a508e63b8c26c85b123b63a3484c92d0a5bb0f7487d52d18e1e1d1483d890512221b0c370820f25ba25da8f2c91f18ef31dc40f51db8dd6127c92b4ee3894a16e407c810102260edc8f2851f10da180432f91db013602748c68ee3103d476e08984a5076e16e408091db23cb41dc57b807c894b044c1db84a518264b4460a50cb8b8218020a2c367028a0d82252d0cb094e142c0898bcb094a0edc96f909908e61c3c98092fd0e7e41ec4bd89011222026c482803911da259c04e809912e21b0c31091e50dc2163c2c889df0b560624401530182260edc96f90d6a5ff376458c5207a40e09647cc5207a40e006a865c6eb02260edc96f909925fa1ce425080792196426483d8976a1970f7476e90caa5fb044c1db92df25f74264977d07b013a4bae3a882ff0f5d4b861dc8758a5a31bac24d907725a14b7e28f840120ee1bac968c3bd077e495c1528656a59329ac50b8c6314d94b1e95385b8a55b026c04e80991f314a0622682cd06c149ce7be8a72a4c323dc5208a3f1ce628ba907c7970e1532b65098c7d145d2d3e8b7836090af0bfc6c68cac83832b6c3108abe82774b8456a411382261bac0e08b4f027618f460a84d10e7a1ce442b92609dbf2b8491c8ad290af18dc31e860b08e6215c93b8ded24e23ba450b8a6d0f2e168c3f9920e90af18dc3218b1f0c7a14ac00983f9106a48d41b08399020a033c2e7867d0cfe17e417f80188277070429581130dd611cc387813b0e721cec60a85b30c66215c5388ee9246a2a1242bc60b225a18cc15885990bce49cc19292351dd249dc49e8985138a298c50b8a7314d229b4518838f10061ffc6d4859f078e0b646808a49054634c459388ff082a02e442b8edea4e7182c9398ee924be29ca939c60b25920d9a09dc13b24c32b4c5708ad924731e5c68eca71191f2bfc52d413b83822d3c30581130dd60edc387813b182a1d1c31f85b3225a18cc13182b1105e323c1909239078e200c53989ad13da2b8c56a8adb15862a643cb8c7b0ada199c33487c11f52347291cd293089a0e740f78dcb014230149404c8fa4c24b441b3413b969e14ac30586eb09a2127439e813b191e49cc8b792ad0b9e067c0678361026e0412647d237191e197c3399238991f173c0848d011bd24b1c18b8a1714da323c5244317996e291c51f8797062d4ab629592348277135c2688b4f0a56182c41892ad24e604ec2e7819f019e197408281330d7d4ab692f92368277135c2688b4f0a5649cc2e7926d06ca19741d2813b0d7d4aae1b3925ea4bb4974530520f93a6292286bc6730c0126ae68a8a608383044c0e08819255626ac39d90d7093e204440c8b79106a363490749ab9022206495587471822209c6b8851f13554aae39e849b0e723f045bc8a892553298447b8a32a48f177c8455229a2de43d2912c0d706cd42de26b84d109b219cc35c85cf03d2348c3014ea9a16e1aea6f6ca6f11ee2902069c0d300891a6e5398a690c422992157d2d9103d070608986eb076e070439d8ea9093e3634954869b24521d4c6da92470c060abc9128d8d24521d4c2e08dec90af3a84742885710b90abe41682aea4531eb489e9047003602c4886918d1e4e3904495469ba552044c7548d8d03821bac34d922524514aa60898ea9093e070439d86eb25524ad497f52a9813e097c436874f25fe05b41068098a4534aa4892c83322490abe1578f7f05920c943518450855f0abc955831f245216e234dcd8d25521d4c6da92470c061a6c2dc92df014d1a6e34e869b2249491e9748dc9053e499a892d1b10ea5410e33b8603256a06ec3e687cf0d793aa608981c10e7248f492387510eb21eac4369152862f23dc89241c19d52044c37583b703821d1c86b849f1b1a0c5c9809043105e4a4c95686030b8216e40cb807d1b960c841ce844ca55b485c7078d42a5273c241418450a0874c0482186730c05410e90b9042a24b2bfc5174317a602449418b521b81fa16e2892d1250b8200642dc82ff01ee4b7c03e874f05f20b6218bd3010c06449400c8167062d449690d93049abf03f48bf41c19b1a0edc08986eb1d521cf46af9293105e126c0e091250b964ab400c82ff0bfe0354966807d25d603bc0cb83a31e114b3614f831905b14ab690d8911123e23fc4958901253b25cc720c335176f0e2472041c18142027c96687af176e11440e08602a527) (ReplayFast.packedGroup 6 0x20bc93f92fb1c721024921903505e60caa97dc7ff12ca26b456a8a2b148a297456d8aa90f2e092c4e987bb09661c2a93fc7ff150d487e0b4875d243e2b7c6618a85229a45ac303874d0a0a4c147ef841f1e35487e0b4875d0e1e49fc8a6921f24d3181c3a683c2a43f1d1c0bc870f0c16066c31f9275037a20bc94984090842107c93489f112d226c456b8ae31536291c52f922b15ba2b148c688071642487c196837518f614cc1e981b704a2093c29a527f95121d7493f92ef9ca2197c8b5527f8c1649d454492698ffe2b5454c8adb158649663cb8c4085970f7c16552538ee601d2921c44d08a207941d15241a25a180a7d8ca991c172a2c3108a8e9acb0c7c1834075822601d437b899f1aca3c2499a8e0b163e3dac1f6807d09fe4bea705c2d324fe382c7b54f098e761f347d84d65a4b220424cfcbcb04722c7a03ac113133e49047848075266a247c98c8d6524d242440e6918c9e133c246b292692122073478d5241a0f60ab499884ff0a0a1d4c117807d0f5e05a48488cbc9e134cd498c892a80eb267c0898f090dee08dc11c823100ea4cd4929865f1aca4bac27f85f90bfe41dc8368285077e49049215253a66a4c6499b916b25de027404c809b24ea44b427f84790cb93c264cf8f091aca4bac2839269081242440e6801b24a549a66b292eb0a0e17e427f9268a66f4cd498c92ef12ce13fc28282ad266e0832784c113133e1bdc99a931925de3c2427f8505055a4cde117875322d601f43d7909120694c660b89211165a182493f909109fe141403e931900313c260899335013a026c9778911004a1ebc27f87970ea620841528993081245ac03e927504fe06840cd8f0912ed4cd6283933388e21d442ac92eaa66341ec156820d0a0a1d4c18187aea65f44b42de5245896e11c227dc6030c0205a427d807c9ba3374448c521182e22cb47da83bf0c1244b493a81a10a4219728f2d2751bf71af426e86ba933f044c39d93291ff2267c8c6867f26523fe48c6816f1bf61bdc11c82310c06182427f850700fa41a498c891e9bf74ca47fc918d02de479465e8dfaa3cb102471c4dfb8dee264c908823a933f37ec39d8113133e1bdc11c82310cfe197c7fc9329003a0064922840923ca05a41f383bea65b0e648d5499f933e1d4c892c79506dd37ee7fc93290e76044c6fd8f1b02de449437b82390462180c30490ef225a13fc28390690cba24ac98cc1c9263144969948ff91e361bdc0b789930eb2449427f916b1326449403e932783420f0a892c2d307853c6e00c8f1a9bf71ce439d81130e1e37ec37b820f047208c47fc932922d6449456a8a2b153230ec52e816f0496182467684ff0a0e283c03e8099022e4c660cf80d49bf73fe4994873b02261bdc4c987530eb21e54410840909fe264c6fd816f264e180c98c90350cb93fe63d68ff8a24b45ac93a860b26521b3c3ff880305860f1c836932d02de18241df83c309fe10843a7858722494cb693a912d0c161ec400e8019119e411c23c88ed0072167c698865d2392142c3ca876d1042240c20a8b14a4eb18d493a532b8bb2400a6fdc993003637ec11d53298a0a1eac3a8532782de484487753038c1644b4401868f05624c0a8e6c41f23994c9631985b4a6470f4c4014caf9046207c177860b225a200c34782b1195d4c863d18b14a63f08e492b531d9f6a44b298dcb15113e0c4a98cc60307820b4c896531784264c56198824704094c4e280801c9ad701ec6b5530f8bb24c360f59150a5fb3dfc03e52e182e22c02216c57d0859484616983c08ee345bc16c45ad803a05bc30443b795fe293a0e5cd7f2259044e2d681130802072c29584a725c20edc304864300424c340b980a125d616b40898401039614ac25383b7163e2c3c16492fc876f072c29585ad0226129c9708ca70c721004304802109521364908930f02e602840dd86bf1ae24baa089d30d022600840e583b70c8611b4970860902e6028497585ad03960edc98681130dd62c7c3b88b0f0592204a955cdb915110ede986811308da4b843048021039606540b980a125d64c34089846d25c2182401081cb032a05cc0dd85ad0a56197403e84910dd60edc3b88af3161e1f3c3e882c90d7e114429581950cba182c2ec907d25562a1a988ca9f0ada2a2a987c5ad039614ac1db9311261e1972988c6391c1601f2986c1cb0a560edc986807d261f05a4834530d83960edc705530b8d5e1142983ca1d0496293a705d30b1afd16b60e5912d0c7e16b4970852b261a382c983846d1afe4812927c049249d4c1e0e583b7260d08fe8a682a51a9608fc984530d83960edc24b930782264c1c8968759261717f47da5309864a453416c5307854a44b2982d14d07814c0e0d5904aa603295c69889c6a5c34b840e585f905fe4b7a97ecd7110254b860e5852b076e17ec8348112a5bf19f433f801ca5a3294c3108a4ea3b70ef4179844ca39b0c7c2285151a2a21ae28a3c389149d072e0e5846d094909de18d844b04ee0c1a7eaca37043a28726b3c8190926451a631c3850692309c526486d94960e2450c44d78a9a156c3f644a590da363417f801c8397044c1db91db094a072c8e644a5876e044c8ed92d10cbe47342528fd50a3e426430383b90eae1e5440f891e894b47341db811323b64b446b384a50e8a135c63152d1a0f617fc65e4dd1a046))) (q (q (ReplayFast.packedGroup 6 0x8d41158b1f221e3c2627f91ee9c73172c5444c3381f216f22f4cf0920e5172e18b86e70bd21dec37b85cb186608ac11a910f163e13fc8f78a84986729c45428b1323563ba22e5c6e7062e1dec37b85cb0bd238e41158235221e2c7c27f8f6b23de01f40c98f791866207a71cc6e7062e1dec37b85cb266a17a43878e391ef646ae1f9907384722c7c7b54f7b9626083c3bd89931bd234043a987590f2a13fc28291ef0f5e182c58f863d05b60ac41178ded24e2026c77480b9127a26144e28a6d149228c450b8a691ac6408c1aa824b164e06241bc81b5201a14d271cc77b1c724aa4784c2d30ef608c47e084ff221d3b5e11c8b1f103138e640c8ed70c6e20d26e8ca6f15fe29622f4c3170ef601d22e5c3170dce1e1403a85cb0dee08e41188b1f221e3dac27f8fc08b970c5c37387850dee3c244088ed705a62c7a18bc5e915c638e453a86e715120c5c7268ae1148e48ac35a43179c7217a453a8a5f066a172c5708a8915c62b7456b89b112d227c42f38747145a0e24593840d08163d7c18b8dd10f322c547ba906b158a3dec5558f678c5618a46184dd195ae092c1c48a75066a1c3c1bc89d31ac61c2c36484ab02122b7453a89b112d227c45b38ac51eea20e40858a11073237425b3c6730bae173a18bcadd14ea2b8c52f8a2d07123d7c56b8335164e102c4b489f1148e0c5c1e6900716a62fa43b2821316ce47a2745c609032a3f122f4c5e915a6172c56c87971c723472726c397190d374637390731d152bc62f08af0990f08dc7b386f68bd317a471c85cb0dce1c3c6e884bf0e7a393464350738dd21df48394e8b8dee3a2c11c82310a0a443a7bec0fb06d13a2e37b92eb047213fc8d54e4d9efa393496c8545103a3a2c52c92738f2e295a745c795066a3d74745875d1f8a1dfc3ff817924b649cc3cb879f144a2a8c1c486291266271a939ca2724a749e45684e8b866a4cd437b87530ea23a2c11c8231052609e427f83c70766026c03e815301ea03541b1810906fe38fa726caff1042207c50a89811272270452c8a5708223d1c75d8e4d10021ffc3dd90c707a2144c7174e4d94ae29644e0893913021d743b293350dee08e4118910f12e613fc05c807d02f22144787883f0d921c12643ca6d14de285c524921f0f2e274c3fa8c869ba317a471c85cb0dce1c3c2f38747046e3a2437b875d1f8a496c6e89273046e3a2437b877d0eba1ffc305925325b239347bc5253903e3454726c65f24a649aa6e8c985138a29cc5318a6d14de2924532879721e21eec410881f20be158c20b826c8bd338e42e5870f0bd212fc39e8ded1a0237a49308c87930a27145368a1714921e5c4e9824b20be24cc40f86c90e1615046434c8b9a8a3f1235ad00719162d4a2f4c5cb0e8e38e437385e91a021ad475e840f14b2295c5178797079a401c65b881f0eba182c32f93350dee1804301820f045608d427f8dd102ce01f235ac8211db23b8472645e99c72340452485cb1c7228c41c28a6d14de1e5c40f865f0e8e1b9c35a8a650bd21bdc744877d225a4904864c6570b7917a6107823506aa44b42f446b59c7229b42e58a6f0f2e1c3c518838510422984204893314e6417c40f89c5130a179c35a875d218e43c413646b58b960e143a38e390dce4cd486486f7041e08ac140827d20460d5464088ff078e035c4fd8115089a112c0a686b5105d36e651a83851499268e51b8385149d172e71c86e70e761dcc2e58a75145a268c37b82390462443c27f850700fa247c0b380f501aa04245708ad714be0cd46a9c24b07120de24d1cae314ea1cec3b986e7148e0cbc1e686f715c228b4523838f1aa5172e3b9873b1c721b9c4d186f7047208c488784ff0a0e01f42e58a2914e224ac0b380f501aa04245698a5b066a092c08a8a0d070e0de22e5c6e713461dcc37b82391c7208c439c873b0e1e172a65ac33524f1172e107910f0a0e13fc03e93310b9628544808335081e059c07a80d5021204546ea83768b97443c27f85cb06fe37541c491ab1495172e88784ff00fa141c10793310b96295c4888e3f02ce03d465a45cba21e13fc03e8507041e4cc42e58db915ca293292dc101265d3b0e0b386029b73443c27f807d0a0e083c92d882110462e7c76187950f46197c3a9827925d2026c920860301ea182c93a80d51006042408a83cf1c7e27e49188981149e294c6768d2d048e3b422e5c07d1d7a36e42078411082645bc4c08939138229344b9816701ea0d8c06a83990b8a172c4fc8d450c06293c305927519da200c5298247079e167c768533194c629b450b88ff1492487c0b380f50496035408a8271009a27ea4d1ce390ee61cec4d18adf148629c419783cd14520a547454fa183163e824d1ce390ee61cec373870f13454bbe0db92eea6330f3419783aca5f70e3c1c989f69c3f092470f49a393464bec53649a39346208457f8a15052a28ba97dcd011bd24bb44c289c5142e28c4524824b164e0de420a92fb13471e544d152fb903e1c1c75d870b124e1b2441d80bb16672ccc1aa52ef835a04ba93fc633248d494e32b8602a43f285c1c48a488dcf1b9c0894e3980ea1ba43be8fc51c7205a483b926d24d138e603a8fc502d21dfc3be92530eba1b3c90f873d1c722b7c5428cc3248538e60b4875d0e1e38e492192ef1511490e8a692689c73182c0d0863f24ea) (ReplayFast.packedGroup 6 0x3cdc2d0938b271b20a48c8538b9bd60d6451953898d1e1a3412d8b1511b215c424285150db94e067748a68a3af3f948b391d6a6d73f0440c4755818a01d43a284bf0f621d544aa89dd133a2a84566936b1576477c63890f11006207c5e2868d05861e8c28a934ea6d74dac53f4755818a01d43a284bf0f621c3c3aa893112f226e450e8a2b2702288463880a521e237645e2876b269d4e0650c936b8b0a41cc40f87950ce64d9a3aac0c526d64a849b580c500ea1d1425f87b10e1e1d544c88aa912922a7c0528c71136e4db45e2934ea6872f1471788229a833dbc7174755a6d6031403a8745097e1c3c40f87950f424e046a0875526854e1e53483d11c5d4d0e4118409097e1c3c9a1867d0cfe30ec9c391f71b1345346c44d41818a207c3ca87551a814cc606883669a831c3c03a8745097e03149b593810d862db49b0881f0f461e8441184090f624d0c5619387148a47dc7718c951e6e1d7428c847d047e4cc48b581ab1a814e1e2048e391d794d0e41184090d864d845b680a5136e4d0c9a68a3b1c724e1653493839c5e3da63158f68a7031b0c5b69361103e1e845438a7d014a4d0c9a6536b818a01d43a2936b071219cc2c29073103e1e549b38a4aa6d719cc9b552fd99fe4bf271cd16f1c722c029bfc7ad063e107c7328450a6d701d43a2858520e603149b5937f14f232349b3537f8b0a41cc40f879526ce2a1c4118409178a1c3c36193610b0a41cc25f93431b7628cc9bdd0771fcb0efc71cc3bd02d24d92062c0750e8a38e47f2933d018a4d566088a18818b03141c48c11149503160628687982229e2062c0c518222722062c70f26da1b0c9b08b6d1daa12fc9aa806700d6262c10d82bd1e6e09d423e93790cce19a48008b150b22211c02880db0b4a1a1c3fc80c502554d563878ed5097e4d549bccc1114f93f9671c80750e8a12fc3d8870f1fca27844d08959144a2a8c56a9379157a04ec87886670cd2200c3b4876b26f64df4371838914ad1b8e371882105c20bac137537d842a1b6c2d585a30312310a9bdc9a113c22c549ba89c6a6f3197c540935d8b0a41cc41693670f2a1f443d587ad104202c420481e308a222f435e50738eee044c9b14fe59c7201d43a284bf0f621c3c839893112f226e450e8a2b26ba288433386690c4202948788dd90ed62bd458a9377162e23647f2535d8b0a1a0c4dc86c30cbe1c3c2f38c8926c628649b3879522f74d6c4105073a2f638e403a87450f621c3c83983890726293c52e936d136e4de405780ab26b94de605286c326c22db425f8a5326ef199c3348621162a3c1c401937591b206149b7c5710d2941ce38784bf0f6241cc4f68aa915864d544c5821b057a09bc1258a5ca0e74dbc4db80a50e1e4db4361936116da12fc8398a9f26e7199c3348af5162a2c5c46c86270ae24dc640181850d2941ce4db870f26da1b0c9b08b6d097e179c9aa935b173e41cc5295355a6da1b0c9b08b6d0cce19a49a2935510b94dbe05780ab13a24d764ec86210d2945ee03a87450b0a38e4361865f19124d8c9ae917b150e1c3c9b3879518fa29729b6c2490f46439a9a8c51b0db945ee2c293630e1e45ec9a8535d8b0a4dac1c989c926ba26d29b5c0ad01521c3c9b4c273049627028bdc70f1bb21a0c32f85e726b620845cf879526ce45ec1c48a4aa2f726dc38786c326c22db42f3907322f54d9e2c2882d23ca1de47bf51e580fa07a48f25365854a01f28bdc65f22f6292a9b1c77709fe18d429853519bb21a0c2f3935110421e5432f917b14f14d464e886c326c220740dc93510e0902963b480a522654d86020803f0e114d0e361933f136e2db410e90d50dc22c5c618885108fa23249a18e2718ea20fa9adc6c31bb220740dc90e70e0a00fc9a84fa7937a0e3c7d35353a4ea45aa71cc0750e8a2b1c5118e3922db304453f508d963e45aa76ac637189538e65668aa1133a27744aa870f1c721fcc9ac8ed51576477c333866921e2200c2d185a515ea0b0c28c908c9dab4d642f3935322da3b529acc7a326b220828b6c54522d94d4e32f81b910421e549ad4ed58d0626744ee826c9c732a844ce89dd12aa12fc3d8870f26a62aec8ef86670cd243c440182c31c721e8c048885d15ea2424465876d2686146476a535d8bc6400a9a9c5e70e1e27744ce868326a64d729afc4ff0a614d7641087950cbe4d6e8bd8a7ea6b3105452a50d587aa43528b6c54122da1c2a9abc1b904d94d564659342a2f720b42c285d722f61adc3bc9274a6a720740dc87070e0a09249a8c54104d94d3e0368b1711c22bd42b8825b0d254c962ee932499131c3c2398c89022541be163906ea69b43c43108c711eae44e4401534b84961c241bd934989564d1e08485cea68b19a406e5073964e092c19b9072a687003c123934189621c2299fc4850ed21b72839c37b036e41ca99ecc1115014cee2a0846309614ce6416933783d63002998c38f162a240c3b78067226a0ccc800532f8376063c0f653158b0a4aa62eb86b6a3d318cc82751ab8c4236a45908d7310a2227441f8299262945ee41685850bae19cc7bf92750d6d41ce06e826c9c571e847154f7b944638e663e8a54981f2ddc2c285dd0c66413c8a887d70376063c08981ed09c605042db45cb896e012218bc07b22f501d62e583170dce38e4607882b0ef601d437b85e924ee)) (q (ReplayFast.packedGroup 6 0x1d451487451316290c11f885b1802464c5388c0f1dd1464e60080750e8a03144c5823f10b64d726fdcddd232624aa42dd2910226197c3aa8ee914e2216c542914d1b0a352c937423f818a262c5218adf00ea2b2c56986c3145227a44d489610e8a12fc3d8870f154e08fc6fd8ac10c424cfc4db91e4a4df3804495926582e248445c783c50cfe0aac00c51e59b522f1440f806d162e1e8c4708af50ae2096c3484dfb931601d43a280c5047e30045218a29181f208c607829514e1303e2c29073229a303c4114c01818a2a1211fc1130cbe08fc7748a711c02216c5428d85242224ac83d8d4b09fe453211fc65f14862b7c2c29073150a20b49b391e50f561eb411f8f1b14e2078c1e68dfb1802182c937423f9b0a08fa4c5c0c500ea044c3a2898b24ca29c49438ec098ab01b458b88e115ea15c462a52878cbe174c700841d0b7644b407c924f054608b474c820d0f5a097a932d29126f64994542498b818a2b7c03a8acb15a61b0c51487450e1e2a9c542898b250e29c49bc8bc5136e1b0c560933f13d226a44b08d4110454de60628ad300ea2b2c5148adf154e1d143618a8513162b044db928714e21c3c99f89e913522584333866926eb4db457a8f6f162d4a1e1ee926526f62c041de84ff0fb605bc1559329003949969948d85883e108478d485b8f5615ec25c885a93171614416898b0cee19d478d87ad250d262e2c290730e1e4d9c3ca8c7d14b51f6e83d817112550bb69bd8ccd13d226a44b087950f462bd458b817900fa197474c8b2d1255031603a8745018a4a4417687db0eba1dd43bc8cff159a44b49258a3d200e29fc9218a6a8fb701d417680c50e8a262c9328ee914d61f6c9ae8a7e8fb701d41769265018a262c7748a6b02261d14948865f1b0a1f6c3ca8821081208fc9b9d12d22d549961768075018a044c3a292911b0a4994411840926f64d565358daf14a94996948916f0cbe174c20e85bb225a03e41928e01249e38e6151920a9c03141c9224d8580ea29fc176c0750e8a031494882ed0c7a2e2c3ba8bdf022620649b585bd104e067403e83eb24c90bb603a8745018a4a443d882ed1c721de43eb87d919fe44b4700924b1dd2361453692431501361603a874524963ba4896875d0e1e1b0c9aa92431b094d565188fe1142d490e0b49242a49744b492d8101249538062ee86c1032e380271cc2ed00ea1d140629291131638e49aa8ee914da4d745405355904610249bd929a9c731c3c03a87b10e8a031494882ed0226262c6c28e39145628849aa8ee9142e4d76411840926e54d564dc8979126212fc63880a51bb22f149a782b11f4f496c03e4e398e1e01d43d88745018a4a44176898b1c723ba43d892911b0a12fc7d3882308124d749b991f726da1b0c9b08b6d26a94dce948934aa6bb29a49a5d14d1fc938e63878d85097e1b0c3878b6d26c24db441184091c723af4411934b25424d564db80a5178a31c49a7534b881238e461ecc3d14d1361650c86c3097e361440f87a10f462db47d3936114fa28cc5438da908ce3d949a74d858d862db49b08bc510461024543937b014a26dc53e89c91a822982578c60b225a200c1528d849317044c03a93250e890bb603a8745018a4a4432f85d305da1de489692410cae16e2176c0750e8a0314948898b144a197c3aa85d3157a19a43338ad512b226844f0811326964d545368ee91ede2bc46a285b5141201f4305839305621ffc3b489c71c5e20841768de514ad4d5608985d325221f6c3ca87ab0f5a2084058840902de41a42da534b80ea1d14062929113162a02948c77709fe160424c863b0a61262e062865f13161de489692410cae1b0c64485bc9317044c03a8745018a197c3aa870f131628ac5108a190ba619a433389b912f224c40528dd915ea024442e88b911964a4450b8f6f162e3514158807ca5231b0c25f83a70fb61e5487388210e0a106499d8e2b86da1fe24c5c1130d8601d43a280c50cbe1d543d8870f0bce2db49b0936d26aa262c715881d0e0a31f452e89b7014a27042a081b9012222e420c8d4104d938ae361936116da20849488ee923ee3e9c5188a69136e36a43348e2aa52320843ca936d0d864d845b6865f15e230ac305912d05624d2c94880af01561a544ec534b95e2197c50785d307264d2c52e5291973e12fc052880326ba28141c99290a6bb19a457a8b1526ea2c5a948ca6907a22c5c57a81b32521262e8a687db0f2a303c41047dba29a197c4c587db22d60c941528e9924451f6e8a687daa6ab1c3c9b686c326c22db403a8745018a197c3aa84bf0f622a1c53e89c9136e02949b94c2b8c0642e461985bd256a47d2607c4091fc9262e83b841d0fb744b415293790ead1d562ee863316ee413c8a892f921721f5c3e6882d031e06ec0898c0f03da36d42db80f30091031603a8745018a1d54563933d15aa2a8c4ac89a113c212fc3d88a810fb62af409d8c7121e2207c411859f0ed21dac177934e8fb720b49ae898b0eba1f6c3e2882310023994615498b905a16149ae86770cea207c0588795250d1d5606280750e8a1d548b6898b26a93c9e00c8f2693173b543ba81130e1e262c34353798bfa0f0a4c5d379097e4a84361881f0f464d844c553798eea13fc2c086410a61262e5e28b6d0d861dd43d893792712182c30f862326d64d3c4c5821b0586) (q (ReplayFast.packedGroup 6 0x361c3338669193a32dc1e88a3f137a24d44be92fe993b24f464e4d8794d232dc51d4c9d946226144e2828314d9318e305823318d6327430580750d4e0c8c03b81130e1e31ac8f28507218a11c46b886091b8212ac9458795176a2a02353c07b0c662ddc85c9043242e44520b6c0770562037432f80c50e7e098c3538d6b02da25944d689ed15aa2a645548ac314e61b0c61386670cd2180c30081531a460c2c2e785e514ba3af408e833515fe2d4468b83b31bfe1fe40fb8c631fb505b60628d6b217201dc91790af0c0605b489e92c51b0d48be1918e99044e1e541e388030d362bfc96847719ad642e4062832300f601d439f82332486180c300816d0a0a44f46c38587053e1dc49175243a3ca1a6c9258e99044e1e541f78d14a3cb08cc635822701364792353c6a701ba031493780770cbe4d9c30192f902da490c93353678cbe42e4191807726ce20b48578e9926521f3c3d686bd03c6006a857c099215d4d9e1ff8977044f089c15182d8a4df197c93792d584660c8c03b807b072e20b48b792f326ba4b341b48d87020949be32f90b90e1e49bc4bb82a31d324b543ca93318486439c540526f8c064be40b68019248744f496246a785620374062873f04c61ec4387860b24de1a9c483c965135a2b5454c8aa9148a1b0c2418c270b46085c2c8858f107e389c6398907108e16ac3b780e524851a9e30583230cbe497c401882d078e1a9c28390c526520bfc22881e300391a9e305925f06461a9c0f186af26c647ec99887ab0f5a006a353c3230c16497c4168803078e197c39f845108aa102413f8821259a10a49048795180a12f48fd86a70b9d4d8e0f186af227a47ea9aec39d03d61152998c8ff196e2462984c507132d49be2f3870f018a098c39f80dd05621a0c19f932704660c8c635930905b20a7c994926f00394c9e4b289ad13da2b5454c8aa914e61b0c2418c270b461fdc7ed81f503ee439c40e85450f460ecc0d9826ca61308cc34183230cbe179c63582d905460a7c8f293310c12141400c926f834a4bcc9378a80a5e720b40f18b80a4df29e453b86c326c237642418ca104da4d6c5cf51e5813202740218047050e464e1cb80a681bb197c03a80c50e7e03743ae877926e63d4423c8acc9ea31d743ff860b22d511e656a8a99217a2aa206ec65f00ea03142d680dd159a11e49b98f510c162cb4301860124de241223cc07501ba2b34062865f0b5a044c8c991df10060f1c7a8916b23ca0ab4155890508f205c432e84ff0c1147968f290ad0cba2414934c4ff20f53d4603d82a51ea1464e566898b26a616b41528f510c162cb430192f9120a05bc9344f51900629fc1e39309215a089c4824103833e01f206ec65f0b5a01d4062873f0e1e03740819373054a3d4456a91930c162cb43018601122249be0b7850524d1464e03d880315020f1c98490ad044e24427a8c65f26e60a94937865f26e608fc19182a500f60ac42d68f5102e24844856860907be0b4c28288330b0e463c76280f304c24bca7a8c971123200e445d88ed12ce199c33480a5050736a497f41038cbe16b43198b7725f22cb48b5816902de49a44bb8633047e0c8c1528113131620b41ef930904fe11540f5810322290376062873f0e1e464c06e8a9315462b5409d84831006168c2d583c701ae2354107834f06ce28fa06ec70f018a1cfc32f91931ea20a0c06e916aa49725ec3108970a43310241e240dd8d864d845b6865f0b5a486415682ab08f2197427f860902e224644bd8971123623b44b386670cd2309c6ec8f65042e037223cc19f02d218242828ec512ce026423c4ec5a4223b1400c5219a3ca492c32e51e582d24c9a141c70f018a1cfc32f91931ea216b4141916a8b5b141c9948ff90b590a0e38780c50e7e464c32f8f5123ca1f4413e82832432472603c91c8a43301f483b819f06d14796361870f018a1cfc32f91931ea247941cb81bd07ba4d74156936309fe2f5448d8043008e4864613536387ba407c03e535da10a0ef427f840919ce1d5a8f2c70f018a1cfc8c9865f1ea24a1c15691930e1e031439f865f1ea24d7427f91e50c114d7603e935d02d218229aec0750a0a1d3c2c3922ea50f4214925c4ff0eb147960b88976a10b421403e4f519ad60c8c11f90b9165a3d445498aa315aa04ec51f84830b46200c2d5834f11a93d46152807b0d86492c4bb8e9925aa1e547a851938226197c062873f23ca4d4c5518a9315aa120c4c582a506462c3c8c98b2d1222089c9848a80a3270a94587860b0b461fcc8c951e58226197c062873f26a61b0c4c5865f054a0c8c587924b23ca2cb44bb926f844e3a64106879504864702934cff9003547961528b0f0c164792925d14d1d8206f28f2d1e5150d490e0278515099d479653c919398d63b0616c90ad041e089c613891a8eab044c3aa898b8b064d8a3aac75504fa0a0c83c423f87ca0c8c11f4755a0ee4d4c11fc2a504660b62062c23f0eea03144c58075047e1f145658ad30e8a1de467f87770eaa303e7608a708eab29c4514865f181e492c3aa8ee8981f29c456f86c313d226a44b0870f154e303c56086670cd24cfc4db9374981f197c9b38a849317031411f877919fe1ddc4c5912d181d262e56f875d154e262c93a8c0fa4862a12600d07724d1262e8788ac0847f08fc6088c0090b73044542423f818a) (ReplayFast.packedGroup 6 0xac43bc86a715820d6c3aac6250ed21ffa1adc9e91352258476142ed847e4dca0a2c0dd15be01d45658ad3018a1cfc54b870f154e0bb40a28a431eca29c41e684830d86200c31486e113d225844d485e70ea9051606e82ed14e22a9c56f80c50e7e2a5c03a8acb15a627a44d489610cbe1c3c3ed8ac10fb2037438780c500ea25844d489e915a62b2c39f8a9715be2a9c1768a710fb62b0432f8145230e0d6a3edc6c3267e30943b58ec286b7044c93a87da828b03741768aa715be197c062873f00ee08cc1ad8ac11ad6188430186011a460c2c2e785e518d605121adc0c50cbe08cc191807706b64b5454242ed81ba2a9c56f80c50e7e2a5c03a8acb15a627a44d489610cbe1c3c1768a43217a2b0482187d98fae1f643bc897719fd410e8219352a17b1b0c99f86210d863d94586c4831619410e2d680c50646396e4c583df1509310e2d585a301ce310a176c0dd154e031439f8a9700ea2b2c5698e5b018a1cfc06e8a9700ea2b2c5538adf15a61b0c387933f184a1dac176423f8ef208fa761c6670cd23dbc6a08c31264220824c5c2a5215a089c49547db931601f48708ec312551d5624186c321aa085c6188e2718421fe41998839095a11a429e84f285db197c2d687551582199c33482ed09fe1f6c304435b8c1631ac1ad8a849b0f078490b416d87ca4b0206ec65f018a1cfc03a816d0eba1f5c3ec877919fe03748218acd154225dc8788aba81bb05b43bb8cff0ef21f643eb875d01ba197c03a80c50e7e098c3878d87208744b49208601204f064479ace8d0b79361e0bc865f095225dc6c384790ffe401c34d4d87a07e361c82188010ffe0f3c7d88f35157a42f454f4f358cce19a43108625154626444e892fe92ef49d435e818f0c0505b606e865f00ea05b48c389771e6a44b481392409e6b037403a897714d62b340b681130cbe2a8479a8a3d065e0f3465b90110c16477c503898b00fa079c857c5d922a13cd64bb80dd02da461c32f80751e6a180c813c60109fe01f40b1816718c6241279ac0c500ea2b348c38f3523be29fc1cb8803078e409c8c3890504520da40cf91e49e6b044c4c5927500fa4384761890492ef05b408980dd0cbe031439f82630f621c3c4c2897712ca26b456a8a99155229cc3618c2708f20b046c3833f1ddf0cbc10b89070ff2389c28d89030edd361e5548a9915aa1b0c61384790582120c53989ed135a25943d885e71b0e2b0c33386691dde37dc4d78e6a9ddf1fdc2c88fdb03ea07dc873881d0f460ecc1d6885302fe3bba6c3caa915322b543618c27058227b44b287b10bce1a0c4c5932700fa146c0bc8e6a930b44b4920860109fe43224bbc0dd02da461c32f80c50e7e098c3878f3512ee2614305869b22d2492c63181a51b0e199c7b786210c4a2a8c4c889d1129228dc6ec8b151dc33d946184d878bce2af44ec923f065e4d6c770498590061ffc1618d8692ef461c089865f131649d403e8ec302f21a0c32f870f130a438432f897b1232246c4bb8483079a4c3c5e98916930b179c518893d130a271453688ff1eca02946ec8c6318624d6c0d28b9f16293cd60b680dd0cbe031479a90af227a45a6301860102ce45a289ec70f0e7e0cfc82191870cbe098c91f86670cd244f4310924b18c6180c3008a79038a06ec27f916f10c544f638782630e7e461c19f923f1ede200c3ff83c705861da489e91e521c34384631d32918c6006a91fcabd151e254454f89d9133225c436180a5090607cc6168b4d0ed608847ed888d245f26bc6b9504394c6299434d8a6d184a410c40150af818a03740b691870cbe182c8578803078e409e81384ff00fa067c917926ca04f18240689026a45f09fc1b151878046461a857c0dd0c16200c38780c50e7e0cfc0b68f350ffe410c1e8876905860f1c85786670cd244f4114926d23cb08a48ee513d922200e447688bb25fd42be5478951153e27644cc8971090630c40f98e270b45410e3b48a6314ca24f44e284830b56062489c4f358226197c4c5927500fa3b0c32f8113131601f493a90b921ae4be430190ef0326063c3b88977014e318e3d68db48ee320b45c0416d8226037432f8075018a1cfc3d882b1064605b44aa89dd159a29ac6318abb0cce3dbc3b88f35147a32dc80386251e293cd6535899d13ba255403d82b11c4a016479a860b0c4a30ac6a08ce69e6b08cc6358a7f044e4b341cb90da8ee301d45358acd23be1dc465b8a3c98c729ac4ee895505621ec43538aa118c628f465b900721aa18a478a4c638d4e0c8c03b823318c64b5453f4c638c1631ac53f835b872e20b45c0935d06d24d8c082416d80ee0ac408980dd0cbe01d4062873f0e1e05b4353835b15aa2a6456186c30cce19a481b8c63148a410c4b380b914e60cbc4f689ad12ca297475e8aff070a0dd46ff87a310821c0c57d8af508ee3cd458b50439d321e5475e882098c701ec1198c6312ce48fc54350378a0e11c464f8dc098c708cc03d8e9924521e54967435b8cbe03740b68113018a1cfc3878c630c060d6c1ff80d10b790ffe30190b9064601dc03d811302e642bc95a81c50376089c3e683ff08a60e7481b85bc86b71804282860321720c8c03b807b185608cc3ca87ad0e9e16f4712926705b20d6c02c92b726620a1a631c0750cbe03740b686a705620314387860b18c6361e40187ff0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x30b42d185ab0ede164476680690ace43b410b84cf024e03a23ecca6913b22a7c1368483184e06cc2d1820f0fee0ebc1d983c71ee5109632f86c307764d843ba87b1139a2a3c5458a630cce19a4212860109fe4dac51a832f0ff21f6440e84110e0a1f6e42288cd26751f661978df11d5510965318b1f084a2bfc5264425856219a433389cd0d864d845b687fb0f621e8c4228af5119a242c2128a35065e1fe499d8ecd176607d446184798dc214643b744258f6237c48d943bb8eea16b484683eb06460a941138ec1215a25ea0a2c637104e109206ec76b0dbe0afc400403581ba01d4062873f0e1e00d45698acb152e2b7c3ed8ac1028a29c43618bc513d226a44b08823189a3ec20a2c035028a037440f88230f2a10249328ddd1bf624ac3bc8cff0a0e44b47de403581ba01d41dd935500ea0eec56680dd018a1cfc54881450fb22aec4118409103e1e544ce89dd12aa32bc6ee9265006a24121ddc7db08f203741dd8145018a241c94d8dbb1046102440f87950e1e1b0c64489091d7a2f14361936116da4a8441180a5128a3ec45188f65193a105c524494594d2388c51d4909a34616f408092a719fe13fc615916f1b96218a483d2a1103e208c177870f120e26844ac8ad526062af2483c81f10460bbc3618b6d26c22f1475e912d0562182c95080a526064e1c40147db828a01d4062873f0fb318cc86b8e8d0fb511e60a280dd0e1e11e456a86c3191213cc40f88230f2a10246ee926512cd13ce283903702d218fc303447989e61f641dd814501ba01d4062873f104610245788479103e1e54411840915e237749328907122200d628390b9006a4b7a483c8230812499440f879515e24a846ee82ef0e1e1b0c5b69361178a241c7b28909064e4d2c3bb84ff222214c43ab83b90fc24a2a484ca7d1ec22c5420b8a4a920f4d849508a3b12324c0c2838fbd206d13ce0a2807509e603123edc6331e5113ce39f86331e5211e60898e8d1f7a33fa1ddc0dd018a1cfc54c83bb08f228d45318a93139a26344a28bc51c4511e639f8a63152627344c689451a3e2f14411840914ee25dc5478f6f1a8218947ab43bb818a1cfc54c8a93028a03743d883bb146a11e454780a51eca36a44a289cd151e26345e2881f0f464d3a23cc73f15261b0c72d8c890c66207c4118795081216d453b8327105a453422886b303d24bf21ddc23f225a0eec3bb84ff0226432c2da43bba25a4dec842807d0776496c6008112828b037403a80c50e7e1c3c2f3814512c226a44f48ad315962a5c56f8aa7178a11e452184830d862d3499f8f6521aa085c61888511842389c27987f9066620fc256846888f32b7c5538479154e1b0c538870f178a4cfc68f89e91352258441184091a822a144bb8ac088f31c3c39f8a970d86120c36e875d103e208c3ca84091bf64b84542414581ba01d4062873f04c61ec438787db120e05149aa89070d8624244b289ad15322aa423c8a73148a309c1608eee921324245e28ce3132227444a48a65146e388e19783cd014a32dc68f88231eb638bc44b818b03020d5c10b8f1099c71b0c5e28483184e00b40528c2d19424d84411876b20864e0c5184909928a26344e68a63151628d40528d1f21aa4d0a483c9e112b22a4c5638aa315aa28fc7b290d5103e208c177835b186224343d285430a76338a1adcc4d0fe6434a0a2c145159a207c41187950812377493289050a0e265c3a8875b05564b7c7a841458e7e098c3d8870f0d8605144b289ad13da2a645548479148a120c613821f042e241c28d876f12062424713922e828b1b0c39f87b10e1e388c5b68dd926c22f14950814506b602943618483184e30b41609043269a28ea0a2c1451515388e361873f0e1e396c40f88231c464d843ca835b08122db405286c30906309c6168ca105821d748218a33064e453441691fb077a11442be82ab1d29410e86a82171862389c3fc8fa7868e169a711c409269629da3edc0dd00ea031439f87b10fb21f6c4d689ed15aa2b3454c8aa908f229cc3618bc5184e0b044118409150e3d6c4bb88e91586388c3b747db8fb2037403a80c50e7e3e9c3ed89e1134225645498aa314da347c40f882308120bbc540841312ee04ec55e904b10053e9e19f873f12aa27744ce8a911542208c2048a7f12ee2aec711934c92ef396c76147db8fb20cfc06e870f0d8625dc5e287db014a2db49b0882325423e9c54f8a651f63347c6a04fa7904602943618c2d0ed64d349c247db92ee1f6406e80c50e7e1c3c72d87db00fa05e45e2882308123b0c53c86c30906309c01680a5185a32849b0876b1c5e29823edc2b1178a208c20487db14c229e44c489c9128202949c147db86461f6a4bbc6c3067e0374062873f0e1e25dc72d882314ee1024761c327072e20b48b7844c9cb7160c8394977951627344c68945151e4cfc9a647db872e0fbc416844c8fb3031411f80dd103e208c3ca840923924dea1adc1bd14f10bb61ee90f4828b3ec49c48a8e81bb037456f865f018a05141768a4306b629c43ec912d248242e430084ff00fa058c0b3892b18c61d7480347d980ea2b4c32f82b10ef21a9c5608a7113d226a44b0927b0c4a3b0a1adc65f26e61de419185ad1cb50bb60a2865f018a1cfc03a82ed225a42e4300928f09fe3e9a176c0dd018a197c0a282ed14e22b7c03a8acb15a6) (ReplayFast.packedGroup 6 0xe3c578442587ba0a14212816902e233fc474d03718c6247a212c3dd050a0efc20f867d23190ffe4a2801500ea1d1402386750cee20b42c2918d063e10945168acf15ae0ffc64a8a46884b0c7c3ae87ad23f50ffe33a8677231a107c5678ad70d861c3c1ee88e908490cf6414881b08aa07945dc4047808e05ce6088944808f01d400a8acf15ae1b0c571833d14ea011c0b98c89120e291c8038cb70eba182c4c290a307fd241e03a8015159e2b5c36181731912011c19e8945180216f4080890707de2612600c397225a2f561f792c082e700540b98047067a29d44a28075159e2b5c36187451dd21a1c64485bd02024a448b7890799fe241a484c5e121151a1e03a80151dd21d145718acf15ae1b0c387860b0c7e44b419283ef19121ffc3ae90370d0e38e448f468781f217e62e985ba82e7011c00a833d14ea2b8c4a28075159e2b84416863323d21d140b98a470bf21a1c50845f9865e0f343198ad70d860e44644835301ae17442db41738bf24bcc3b881e90c662b3c56b86c3191230cc0b98b76808f005419e8a7515c6251403a8acf15ae1b0c5708aab008e2b143108cb7100624245234047808e005419e8ae3128a2b845ea930f14ea291c19783cd155640445084bd5802a01d45678945008e2f545708ad70d862aac567873f153630b43ae8e5b25aa45bc03e81e90ee12f5641693150e89011e00a833d14ea2b8c3058047161b32dc52340478c160054555833d14ea2b8c4a28075159e2b5c3618ae1008e200c484c3c7118e1cfc1cb8908918f2b14555870f1ede2b3c56b86c3267e25a44f883cf1862231c3ff89b10e8a28b425f937d23d611f4355892b848e3aec5d9854309611aae71391a71071011e19e8945105a18d493a916f064a1aac39f935d00b2011a355c945105a005403a8acf15ae1b0c38787450b0a216c0f586ab00ae322427188e98956311242dc5d70d7d0cf600a8945067a2cb447490b9229a247c2d6c77724d10cf600a8945067a2aac89683df0ef20a942d6892a867b182c00a8ae318d6182c00a833d074e2b8c03a8ad715c2216c562922b15e32b3c38786c3267e291c4d8896913e23d945868a9b0e7e28b4649821d08fa40248d5433d802a251403a8acf07ba0cf4474898f95ae1b0c387863f225a32242798cff054a24ae49583c2867b25141ee801511d20054555894507ba2b8c42d8ac51ad60cf2484ca9b2062309a19ec01500ea2b3c3878ad70d864cfc19f89090e7e2a6c612876b067a3862484c075002a1c3c56b8acf145a26dc30586c3267e0cfc401833d874e25a44f8901b02f233fc2d6817900fa14849348908867711f42cd87f9067a0cec41c4977854208b48b84945802a2a22495c5fd02e24a7c48f490997aa247a483c60109fe180c85c811318561f443a785bd1866195c905891e91d32cb485c891f055a352c1e181c502d233fc63148cf98c6463448f82ab2159216e31c927519fe216c15287ab0f5a46340b783c290b70a942d68e99215a247a3f0c2fd077d1f661648b1a8d4f0c7c3d68e648d3f0a741de4047a4ea0c9c31c8cff044e25dc3b88035218a4d8c02346878bbe4c322fcce5b16ee45348b78193080a33fc353442588a21a7c0f580571912138a191c01d119d0c768a6841f08a1051673d87f8818b007c0824035872e08cc14340158d0e005401a80c500ea0c8c8b6933d084a1dd40898145103220442de87e10f9a06749af898f00f9051639f885b0e1e10943ba8113120e17e43ba8145271a29e20a2c77526d6207c3ca8d33103e1e8c3ca92a1178a1b0c9b08b6d0ff61ec418e8587034a2bd443388e9028a1f6453b83272439241e2128c4a90b710943ba8113104610248eb85f989fe14c43f08810884b2c7c2fc881f0f2a265a191c015006a031403a916d06464cf21ddc7cd0ea50c8e387873f06463b5442d881f0f2a0eec85c87750c06180427f850526d64ad418e8a651b5e293a18ec5871046207c3ca8bc525421b0c9b08b6d0ff61ec418e8daf1eb6219c47481450fb229320a2ca8f147605142418424863b443418e921d14c10eee36183ba90b71dd43058b1f0c6e216c55e868d103e157c3ca92031501216e3619361077618dc9508b1f0562182c3fd87b110462f146088a7714c23d6c53e8a7910ce23a44834015802a1a1e42d8034884b1fe480586e0802b01d401a80c5002a45b2191c775022618f43018601103242e440885bd09fe1f3432b92b507d6485a00ac70f0e7e1dd40898014828b29a41978a3a802b197c3ba80150c7a180c30085b50b7a13fc2ea936b16b5005699e865f0d860eec9b08b6d0bce051421280150646208438290e703720bac1db85410d0e120c6138c2d194207d41608af51d9a39dc2d143238cbe180427f85050b0e1dd49b586032172109436183bb26c22db43fd87b10f2a20742a287a3256a0c8c33489090906309c6168ca10582214c4228af51cee21ac48589069213299451b832f1d5620a453c47d996da1b0c6138c2d058239dc4834323919e0c7490e8a7c802b109432f86c307764d845b6860b0646208438290e703720bac2a083b70906309c65085a303ea00521dbc3b714c91a1e4ec826c86472c7c191860b0d864d843ba85e7103a15143d187d90cd23ad458f82b10c161b0c9b087fb0f62214c4228af510d6242c34389078d864d845b68483184e)) (q (ReplayFast.packedGroup 6 0xcfc3cb899d13ba25542d08aa123be2954878880320be358c57f8765227206247698af4850700540b984f300ea484c3a08743118e1c3c1ff8283068e32bc77f875f157a28fc40f900d0ffe36a47b2879f0c4a4c021a3c4bf15e21b0c3cb8eff1586283c52286670cd20e448e0898313da26b4131882105d6312c42e884b1196014c258933b025a11643fc83470dc1231e03a80150e861d0490984f302e620bc1ff8283118e32bc1ce8eff0ebe28fc600867d0cfe200441180b1078e102495948c7897e231c4d689ed15aa2b0c5228a5d0d861e5c3338669065a4704128885d1196260c4c2d33b0ff1231e77f8abd147e295c3338669196218943138f6520be271a141cabf14822b4456d870f05062b443618adb134a25744f280a519123d946d4881f10462f1471787951c0210244c28a6e850726944ae89e50cce19a40528f6505050ffe1cb83ff118e263c6348caf99062b52634c5d30ebe32c430585b90b6a20040808499078e2dde960807c931f231c64184fa918f12fc38789e512ba269456d8ad1157e1b0c4638a0b014a31c406e8dd9178a3152463cad10d8626944ae89e5067e0294644934d1c4a2a921ffc4bf0e1e0ffc463898f15e32b5455e875f0cce19a465886850c4a189c3e187bb10020b8c15d89c6931f0e5c19f84bf04c61c3c36187971dfe25944d689ed1586283c3338669191238d44c18bb114ba2bfc4c78a731552174c0b6912d0b69263e3618d6304a23b4442e80671196493423e84b0918f27944ae89a515b62b4455f8a0b0d86199c33480a501ba376458a88d9186215c43138fe287ff01542d083ff09f516de77f8abe87ff1b0c2ed865f097e0ffc644898319be31a21ffc70f15a22afc6ec83fe8b4338944848425a35243ea1ffcad10d862b6c4d2895d13ca047438780a51912389402380dd26ed05ce2128075002a1d0c3a0921309e62b1c5648797103e175c3398acd158e2b243cb899d13ba255434182630e1e179c0b98a3d07fe281c1c88f55104206e452a832d20be368c13685a1218e2a843ae863316ee044c5ad85b68b431e5c41081b907220cb46b1905f190209b411190c7111a1d946b943ff947a175c4ce89dd0d06179c1ce81eb00aa05440a78a55219a035c08b832d06a60f1c410905f12661024136844b0a660c6c46f41738ce62bc45638ac90f2e208420485a11d0e0e5c33983dd02e60efc90883ff06d1168641081b908120e5c2eb899d13ba1a0c2f381eb00aa053c52a8e87022e417c1ee83bf04da231c29988de884b13cc00a807524261d043a1842515a22b543af85a1131d32762858fe4931f19cc4c78a3f18032b543ff9007103e208c3058a6d0f2a42e42048984931f19cc56a8af10ffe207c411860b0812435c200898e95e3300457845a195aa2b443af895913422784341870f0bce1ffc40090c7193a1e7c40e85a104da28fc0db88e914ad32760c687bd0f76208415d8f770a26360a2d0c39715aa2b443af8801078e1ffc305870f218e175c32f89a113c21a0c2f3879f25f209b486b8603034a06dc0d684ff01622bc455188c71412295c1c5893302561fd42d086dc918f0c6c0f5805502a2112c20f9216884b005421288c71927320c56d4c4b86e6297261fc2592329231e00a842515b613cc03a92130e821d0c4c18bb1095615044638c3f148923c6036862f91e218ba61fc9ed135a1a0c2f38b6702122974474825126ad231e32f8adb0f2e231a619c8210ff20bac0ff9086918f0e5c52e8aff14e605cc5c34425802a01d43a08425118d30ae4918286980312649924af18c6648a49928173216d10963618424918f005403a8741118e1b0c644881f104610244c7c7951c024b644c2cddd24ca4ab2463c015008e3bfc4d289e50d861a0c279807524261d043a1870f0bce02946448dd922f61e8440e88c7148209b40db8a5911d30e1461f48c79dfe1b0c3ca87a1103a26944f286830bce380413681a5036e096c46388e9128b282c1c58a5891d3175c1cb81eb00aa300c0a88a59022a4b9411488e914de47d47588b8f04864122474cb3f0a0a481a463c1b712ba279425f8263118e282c977812b01ba014c0718110918f175c1cb81eb00aa300c0a88a5925ca38fc1bd822914de090c8a046878c4a1ffa27dcad1158e2b54551813b196113ce540801500ea4aea1ffc169020905ce119822924ea13ec59692ac808f2a9477f8aa8802b05cc023865f00ea00545678ad70d862b844b489f10e1e2b8c1ff873f15361a1c5628c89128a23a455584f314ea31c44638a47065e3d943fc8f6110ea225452385e70cfa19fc8c682db24560cbc1e68b5306a6085c78980c11e224bd498c48c7959e1b0c60085bd020233fc46344f395c22b3c56b86c315c62a6c56288e915562b3c361867d0cfe463420f84f30f5a49946ee891e91d318842418c27100616ac10783c701ae0d3c8dd8a46919f030407548c78b7a30cc33f810111d11a1e339804687ff0054571804700ea2b3c56b86c30e8a0ffc53a89450ce6231c3438906918f2b1453a8aab0c42231c401442599124c921ffc0750e8a00545168ae3008e2b3c56b86c315c21c3c4a283ff158a10944c28a471fc24a443ae914d022613cc33e867f119d26165678ad70d860f744c7890799121072212c3a7008e01d400a8acf15ae1b0c570870f155618846448425148e) (ReplayFast.packedGroup 6 0x15940368459119a12c24c5cbad002a01d43a0874304c605cc19d8911076e1d74581817912321b0c3878917191244cc20e875d14161b7c10f8391134a25744f28b0302f21fec552898b090a276c1d38d731cae22c41ec4bad802a01d43a0874304c605cc19d83b70eba2c0c0bc8919097e1c3c3418bad0a6f1e5c5b68b4b22663ebc3dd8983043e144429b4bad8d061b0c3fd870f0bce27944ae89a519122d2c8999325043e2a94317c48513b601b43178b2092331b0c3878a411db226f449a891914761b7c3de8e3517620ae44618fac92332c4c51945378a6e3e5248bc783163d0ede0898911067605cc03a80150e8212fc3a18263076e28fc48b891923de2a02578c391065e34b47d48841201a404464082bf1d35245e504839112b226844f0860b0c7a2c7c31b8aa305622af40728c291ff616ac7668e27090a2124618805303ae04c21dbc11300ea00543a083b7122e246627f8cbb26bd245e03a80150e8205cc19d891102260edc8f78917131e246248bc919264a20641e3914913fa28cc530832f122d215e27f8856931727944ae89a51482282c55f8aa514de0e44072832f0ff205141a9858f0b22085c10f83cb107e276c428861f0b55246641a881080e30a945878070922f404453c47db9996162c2a78750876f05cc58f82b10c6e190431e860b0d86044c488833b00ea00543a087430e1e38044c58b7906422bc43cb8071103e2ec43cb8faf13061b0c9b08b6d097e098c2a087db122e085c1db879712323ea457f934514a524665348a4904a24d1248bc9830a821e5c7d78bb10d864d845b684bf16961b843b08459096223244668d7d090e2c8441d824d104206e442247db8a8228ec51886691f522bfc3ed8c3280e30c8411382a5037a2cf416c89171232083c1c8807095e329045528b2115e12cf615290ac95e327944d28a4114162a941c880e518521fdc0a285ab041e276c16c8841054a29ba4c5c015067605cc31e8637106a262c54187971222204c68083c71a2a48024c5c6412292204a17dc2fb04160982490c3e3163e0c8499a898a922301d400a87430e8205cc5788c4b073a01542ed892100ea00543a085db12222b4c3a1817315e20e7402a8113175a380456c87970c822c7c5bc832113163472488c075002a1d0c3a0817315e20cec59e8a3f0bb6312c1ce8055122224863c08b030c8607940a8814f01fa06445c7892092230e7402a870f022638044888bad90320f8c5bc83f709fe181c9538d23029924461ce860b0c7a190458f8aa316f20c841138911022a05340a780d701a2077c2d28b8f0fe61fdc05892cd041e295c1c28144967b01d400a87410bb601d400a874102e62bc46718c6900ea00543a1874100aa2cf43ae8bac9243162c30386030802248259ecb3d1a6720640b94b3d98d201d400a87430e8205cc5788c4b073a015419d8641163e1e0c1908bb1167a090c665858b050e153c491875698d301d400a87430e8205cc578833b18d2338e5bc80090c8213fc0898531197715d49754c698bb631a462586c3073a01543878cbb0f022c0c0f281510322322438284ab09c62e3c2c54cbb8e1e044c40c86c30c822c7c19090e70e0a090c255828709c6248c665858b0a9e1d5a634c5db0f461e843ca8c4b157e29044d2895d13ca1b0c1ce8055097e1c3c63488190eba2c0c0bc81e502a2035c07e8aa50dbe087c75b91330cd212149a74c69934a279425f860b0c7a2c7c55287831d32044c6348e01022a0092634c14d029e035c0e885ab0d1e1a5424286691aa9312e41581eb0bc63e5a5e0c5e10b692bc60b98c4b18d22bc458e8cba95e300545e0883515e220440b94bc198d22f0403a80150e8231a46258af102e6044c4c7914919772a043cb89aa98d300545414c4b95e205cc00a8c4b106a2052625caf102e60054541881917831d745408075002a1d042f1874300aa2eb63cb870f0f76157c59ec70f0d861e5c6448bac95e305cc00a8b1f15e20fac7bc89aa95e300540b98637106a190c5a4433b82e60cec03a80150e862bc41cb8bc104522cf45ff4c0188e61b9259ec3f310321e045818783167a03d4953850717252cf60b48b3d21092bc61cb83f325822c7a4c7c57f26bd13ce40c922701f62c0a19dc17300ea00543a08743067620d48839052867718dc3398603067649fc99284d1016e2d9a19dc63721ae10042eb86730c6e180c86b8e0109fe3f049b587831606195c0b383670452493a141c23300f905ce03a80150e8212fc3a1870f242605cc4f8896915ae2b3c56e8ae30d861d7c19d8ac5050613cc5238b07043e32ec40083431b21231e3108cb089e72b745678ae30ebe2b5c3618397236a083c1a3c801078e0d8219dc683002a05cc56e8075159e2b8c3af8ad70d8625a44f8870f0bce32ec5cd834702e62b8c03a8acf15ae005456e8b9b0e1e32ec341875f0d8626c44b489f10bce0cfc40087ff057e063428b833b11dd0d1e523821f10021ffc1ea83430a2e3fc4477433b90021ffc15f862b20360cec6184283951205ce0b9807505062aec00a8743068e28f45668ac9158e1e5c4ce89dd12aa098c3878f551b52207c806866909e6417c52a44f381223c8c1ffc8a525490d1e03a8283159a00545648ac70f2e05cc55d882f09e61d043a1870f103e20843348409068e3a1c1ee83bf1a864a4a1a3cabb201a))) (q (q (ReplayFast.packedGroup 6 0x188c8f3c1d70d1d47963889110a3b712ac27051d79046207c20487951bb9472694d8ad6a377115417b844ea36b4afc52e4047808e2aaa8d9ccff23f546ae95c8a7ea3530e5c83842f585220a3417a8260a34f45bc1b08239265936de32f8db71511324e6498ae2a343188492f491b8032007400d891aa32b1dcc8485191964214da8c3c5290b1545ee1908235175d45ce2f181e10d7545c624d807ca2db151429c87be977b16045de516981ce188c2d2513d9bee444458b8e77223b039c2d251118ec6087c5a5506b9ebe41aa1dac77b076933b639b8ceca20f1a0c043510387e24472870c39b23413a7e2c691729ca73a7c72950d9904e46cc68890d8a0031c5c8004f579c263d5a26ec76309b9238e2a288e298ab384c62a504b9c26412a4f7d03f13dd3b160b88ec4896701042594d1ba07e346a4e1c6a913850eae38883aaa19f02b498d4fdb805a3f6a865c41f23b53e660e192149ccb00747cc46a58d4a3992864c24b22053a863898dd88e471c8c75045eb867e17aa126c6cb04991a9e35286a6a18b1c5c9b644df80f6137a85fc72523693b1e4168ec6806b0c8401a50bd8d964c5a85bc16925d142b63c69202a1470cbc8f34ecf871e3b3a843c63d0b6941f619f8aeaa0eb16cc83e49879056261a830c1bb20c140b6236902ca0c70b5c8315073962e30c457a824d10712ebe1ce8bae9d2f3a5c244424d8f36093438350498f322bd2821c0bd1e2140de3bd86ef1f2b3e5437850318fe22d842c3501fa01608dc148828d06360982805c23120e9401629586ee9fe3092c61c4f8394c23e0c5444fbd841e0da27cbc23116813e5691e8f2985fe3ca20f8c1a3037e07c24e1c6ad09d613a423589c28b6f2b0c55d8abd0b6e2b12023c04715410416068819102093dce5168e3f14293d4659a83629e5309e43ac4f098a5e149c3f84eef87e2407a76acee914d93b4e5189261148d3b468038a469d8337b456e4eb786020982755cadb0f2e2b8a74ccac90f2e2b3a74ac0a125953a2e29787929d0f08e47444e7b9d0e2b3a72dc01b2441388e35b8dfb8a9214742c44df189062a6a167c2cd059e0d9a48bc019122d372e0bc807c95cb103c1c38ae49b5b4a645324d91859a0b4c22843818702290a490c0e7124136168038a709b0708e437b4d55832601f26a0c51726a134ce51e86c3147d338e12c91f2997714843014c899ad6180a634c50721723a2c8c34c57846a3a22625c505134d100e58d82c9080530ce0df81c9029d2eb60c485a496db0e5c92a4b3d872e0d8a592c4ff16492bc6190844a931f14bc300498b8d7a06ec0c7926692ef29949838de5149d25ae7a083cd221913de27b860092330f944bb4917803600744824907865a203a2fdc5fb26390dc638483710ff112960f486bc876f0e74229433b879a392a13bc507094905ce03b925a80eb04540224071878e0f8c1a9832f14e9005613b8075159e2b5c3618015136227c40b987410e1e0cec52380710eba2c0c0bc8643076e241c55543b78d8614dc199896a87571e6c87382df0f7901c648c83b702e60054089891704ee0cec5238919076e005403a8acf15c205cc3a18aab07562844072839100e2478457844dd8ec2263c6184071948e28441c88aab01ca3fec4d8896913e2182c3208b1f185216ac5bc82b100e2389c2428a75108230c21d5c33b123201d413b8ae102e600543a087430756262c1ce8055022647bc40c807926be110426e90ce95e3315c924498f9ff60d5471386db0b4d262e56e8ad70c822c7c5bc82b10642089c4c58a750e1e182c915898e8ce31e6c3da867115e9263e5238aab16422b3c4d8896913e23a4c29b8761131e085c36d8c42931f291c1978aab159e1b0c0a2498b854a2cf4587891e9243037c4ed462f8ec2310a1dbc07504ee2b3c56b86c3002a2b7457089b112d227c40b987410c6e2464625882b178e28445238c89264a2aac34187fb0e1e179c1db875d160605e4317491984ee2a22488c3c90572339213bc27700ea00540b98ac715921e5c4888783103e197c8468e86922301d400a87430e8205cc13b8ac9158e1e5c53f891114fe2b1c5648797103e197c78486009223190458f8b790f060c8411381131c02241459e8e86876f20ac31b8113131e464213bc27715a6005456c89110676290c0b980750e821c3c1db8b030c862a140048921154e1e5c48c492182f21d7436189e9135224845388e030b2214de3618536924305a45c786071b0a401248bc63d0b7a47848f784ff254d14de5a589db0db90ede29b83b702e60054699885716f114de13b811315a6005456c879702e601d43a183b7124234721dbca8504ef1c3c19d8537147e2444504801515a201d43a08173076e245c3ae898b157a36b45788aa304ee246640f865f0c06174c48c427782e614dc00a83b70e1e01d43a187410676244448b8a3f14122b444c5875d157a36b45788aa316061e542e985b916b606740cb86031f92181c40a865f0cfe1d3441a88230162102413b4af1957a1e0c1c88ad112b226844f080e51ff62bc4536916b0cbe295c19690931f9e404464082bf1da1262e5898a808c5f0e44072862f0fe61fd485f462f960e1b7410f862e92332d6c2dc45378e1e01d400a87430e8212fc0b9833b076e1d741318b0302f224644c587970a6e2db45a591331f5e1eec74b8983043e) (ReplayFast.packedGroup 6 0x479a461cb4b0f7a230c15c82651f59346668c8ab71586183455451798cf245e28d7c32d20a946b6409881107d634428b8cfd90ed94586831916097f312ac5fc5071a2f645c2120c28f051a0c841204d6180fa2dec69440458bb601125fac4fd0ea125c63af8d468b9716043bb87ea8aaf1cf48384283873a01549a6828e808b01141ce8055029a369407881df0506155c6b085cf096e493a2abc283008a45e2141cbf5008a01541ce814d01fe035c1418de10aae153439e873f002a138c23980470b4e163455c8ab715622abc77f8ab2850701146d281df00aa0e740a680f11ac2172c02a839d008a36940ef8d61180646b414189709ac308a461f801a92e32fd402a839d008a053407880ff180625ec4b889670c42358439e873f24c5358680f8c2e8507008c340801505ea46bc1414bf59ac22fd28c3c23305e935860228055073a053407880ff235a4e1c25b8b9297eb01541ce8045029a03c407f91ad270e2e4c1f98c0317ea01f411991dc97eb123427384e30e7e15d408ad1870a4e2062022c39d17ea04541f98bff06c204cc13e804508952d3e2978654822b2d3c022c117022a2fd400a85db235a05d41ce80551ac20c6c1808287006a08a403e8045091a483627e92449ac3237c21484b907ba0f0c15282ad00fa01142468d60a35b0e7407d912b83ca21325a7c117022a176c1ce805522562d3c25b84e3235a176c1ce920d109a07948cf520d873a03ec0999390969f01141148c3f11be12e42718575169d44ae08b8115073a0154906813303ca44ac46f919f091a01141148c3ea257028c8958023091a0984972c03500f948362d08bf50e7a48342398117002a1cfc2ed839d00aa213406b80fb2722123497281f3045230fc46f8047271a20bc2db844f07ba169c9a887f30b1a163c55b899513aa253455986ab1ee94e3633c857f09c6304c35c538784520fcc8ee4bf5822e4e1c2ed839d00aa03fc07d813317ea4b949c684b709cd2fd6011822920162fd400d84b9185d4e36972848d22de01f4190938ca72345bc578807ca71f13f4238538da7160984147538b8146027c18d828f012e112a8cfd16f233e01f29c3c39d00aa0d8c9c3828f087a4e262ed884ca70f0e741b28229073a0d8c1f783dd09da0fc41308303163539b61c883331cd94e162a7855b0d7d4e0e24e8d44a6fb163455c537b93b6169a9bccfc50dee08e4118910f0a4201f29bbc63d0c8e299c3318a68a6eb04d42e7536d835606a41bb4df1955637c45675335a66a2a9a483c3c7120d26ce3bc89b30fd14d4e9529352a6cf08e43784e5b803a396a9b1c15d1e214d7e4fd8ca3146140ae3b2902a876f077c1db535b8e72161a9abcaa9154a32c4550535588e616aa66dccdb14dd4d465378a6b14e61a6c658534f82ba07dc1d84f679ebe3d9c835530f8f364c3a9a6cbaf040e09829a2ca59070a29029a1c15d07614cf611b839b06c14c3e12890e6a57b083c0894f2188fe2c6260ccc1915b24c3c5644c1998323c8451452bba5762b64564872b15294aee95e92bb152d4cd654b848315952bf654f8afd15754096812837499b729945348a6b19b6298a95ec72525794cc655e8719157d4ca65a1823500f94c9e4448220a64b1dec75786e70ded4c8655e871f151d4c769678a9326371cac5635311a6222a9296ad2d515261cc45684c378e2630dc145531788a2050c2264c178bc2305a989c71314fd4c3e3968a26a61b0e8c2255127a0c6449a981cacd176a2b528aec73d22b940a696d902913ed4c060a084e29b4b0e746d24bc1978236aa97fc2310ded4bf6162844aa5eb075479152f38a2e144434652ef94821c9451e44e58e86015c27252e9a54a4dca16fc56d25e224ec36191c11c6a1c1416f8c31095e2c52970cb151ee94b7e0809234a5b34bd41d84e478bbe391a96ac7190e3e2a52630c55f18c108be11786f0a59f1c4c38f8a90a59703fc1b45071873641c280bc44f202e114a95fcacd148a3f8451552bd8e622a4295dc72715954ae66f5835286330f7c18c844a99e3077c67852b7a29a0ef295ad25707ca0b1c1e14d0b9a16266a959ca6f1bca2962254c52b09514a9615287790ea53b163f08ec4a53f028c05093130c014a6651e832d14a947d63209149163e190c58182a523e94a4e24d914899ef2b7467b8acea4b7496c5075291a57a2a22947d1ab15114a2e6cd8bc8a4ff208c544526f8556349a934c2d50481499e5358a6d14ea29bc77f8a72a4cb0a947e287588deb1bd437792618a4601f2651c32d1945496e5048a0b1dfe281a8d5d1ab15011bd637a82d50ddd493652f91b514ad443610e814495cb4434823918d1e4e40ec57280b0a4932b743af8ace9cdf28fc5238a451cde28f2921c0e506ad48fe03c80770f2548be4aa899d13ba2c62914ca4514ba0cb45228a5d141e48861c18c80a42b2b5456686c324291f863f083c2a42b1c545a652118b1e16ac03688c50911482e27484e70a4a162a8fad1f51afd481e1f08fc4a38f0ce441f45ad855a481c8e387ab003605bc1e185ad20ed481e3d682ab238d011e0238aa2a4071e1c69452018462450284cc07704722d0a48fd099123d41e683b907906c608e407d807ca10b1df4842499f8ef6267c089c6f702261bc28fac5fd078124ee38d893aa3e7211c6188051043209d28f7c473099547ae2398ba4a3d3)) (q (ReplayFast.packedGroup 6 0x6c1208b931876411c1cb82630086011448d882511fe2bfc20789011712245c47e8e4d0dce407a412c241008a246c00c801d00362e4c61d88eb06463c6c69792dd23262412120cf1b003a006c00c8f4104820e144b942419e82463400e801b0032418447e90470482209447f892907be0f8c8a683c71876328c400897b0eba44b427f93730c0e197c1dc881f12d71e543ab4929803a006400d918d1e8241848238241104a23fc47e8929231a20848c6881f0812005400e801b0032197c59283bd0f5e0a941939373278625ea494c8eb06464634823832d1a9e007400c801b20c2209447f88fd1f9e23b402188bb00720254494840912d6396c1938c110162005461d87a1051636a458a820f06a20f4c64e8c3092d74ee48c649298f2a0ddc08583751f9e007400d801911da22ec01c8823173e197c0588b731d0a396c89b92e912f520961968fcf003a006c00c88ed00722bfc71f840f108237946a78b9f15ea21dc44b80b1035e093c15ac3b31a2e0ad414b42419e82411c19680190036007402188df012a40ec120839d078e0d441a9820f01ae0a1c21e81468483006c00e80191252259c81d839d1e82418447e918d00860254825882515fe23fc1de9323163e3dac00a8240904b23ac191918d0036006400e903b073a412c09e8025104a418447e879512d6103c47f8d2723ea42dc1df48258cd2105c9dc8824a09723ac191918d1a6210244b5d18d065a25aa7f2d04b231925ae1ba8377003a006c00c88ed007220845cf8dff018e02c437f87f8925340ec4758323231a3d0400d801d00320124476803911be24a4204882110462e7c32f8669208e173c19683751bfe175405886ff16a225ea494d18d1e82007400d801911da00e4823832d12663f9447f896b239e2bfc2078353017a24a2991c321058e0a1a8e7c01d0036006447f896b1a2d3f9600d801d0032411c7a0906111fa463447583bd1fca142c27f82a50646007400d801926464dcc32f8c8d239d4c8e19689331b5223b445d803912f6492c87888030eba0f4c3a88f070f2a213a8fad1f5227d41864758323231a007400d8019008600e446f85e70cc62e24340881f08120bbc823832d126636bc47f932320760e749e5896707c60efc83081750322051a9e5c6630c2236a49e4c59f13961a3a991c32d12662e24331881f05de006c00e8019009223b445d803911be38c48ee897b0b9e174c058891b1836320c7088b151cb630c45c58c3b2373184499148eba31a006c00e80192792493c2e8897b2372246c78d80b10e3e23ac72d832704c623b445d90472786005439d8e09120a16343618c2d09061fe45a691af0582168c4d783370c2a3eb29e4c8eb1cb620b4193801d0036006432f85c1208e207c4118daf0f2a102447f86a51626114461d83c7229a4ab6401860b1f6523ae058918d2372246c78d87970e621ec4131801d0036006447688bb1906208432f924f0bb21744823903b12f60e2c6b18aff11fe4f2461d92ad1dfe40ac6978f41065a368c6408f5511d54f2600e801900363c6c20a838b0e6223b445d8b931e82261c1968c8101ca4044482821f19e61b0c4c1818d1a823c3a8dcc01b003a0064024804311be175c2e7865f237202c49e38c8300494f1e2c2873f09d14f16193873f1a6d4f0e00e801b0032010c04a828f05160dfc1cb839d041e3d04823903b065a32029e0c2a51a214efe413864717bd4ef62c284e2a777006c00e80190b72493c2da90470162197c24f918d1b5e23fc053914d103e208c64187950812396c9528657077d472e03b82a5223141363bf904c964b46342048d27054a472c03e84ff164a0dbc30051cb881201e49a580a6a1d702c41ee83bd003a00643ca87971cb643ac8e58fe4a1d72c041ee817520c201e40c888630a12495c83787730ea12406395801b003a00649dd904b11da22ec01c8d31120218943138af501222c5c489876b10020afc15d8b4b21d54eee75080b0a0971e8405849019a62006c00e80191202464c47688bb00721ffc401859f05861da40588ea115ea412c0538b170cbe198c6d48f6f11fa3d0447f816d26e5464e39586830032006c00e897b2496120c40185a30b560f1c06b88d5041e0d3c7a0919306d1474634180190036007447688bb007225ec92588231a62105463890f11006167c8e853b98f2e02c29dbc5df1de535b63228d6ca76b2aac3108ae2a767038c2d253b18fee0e441a953af820241429d6c52b06ce49b42d98654a7570e4c9968a10a2e3035c07f85a51555403e83181a10dee14ac236900f00f905b61cb816c923f09dc48f50b58b1a251c3ff85a30586062428c8c31108601b443588c512164eac85a80e9068a45c43fc50b5801a02fc85a53ab8b1a168c28c84830ed94ea600680bd1d3e3eac29ec53d09e14e9e52b8cdd14bd4e8e2c693a29b9f2b8c3318ab69a17373c57140cf9336033c68553a5a5a229729d1ca9f15fa168a9d0c3c3077a071401952aba55629829cfc9430b4e4e7654c848315994e6e54393998c2e29e27dac24b095e1e6438544079f6a101c1df4dd38ce6374a9cbc7ff1006143c0bf9138a72b294c3318a50a72745241df539194de29ac4c18a6ca71b29a45318c7b14dd4e1e40988150f06344a872c76121c94d363c18d109fe3297c7f88ad6a4c708e403e5245895a12bc57c51dd8c26) (q (ReplayFast.packedGroup 6 0x108c54381bf08aa2b7c2048acd15aa2974522837f192a28ac1ce8a0f065a23a41ba810b04861c4c4d689ed02f244cc5a5853708e6083c554828b00b2174c6a244238d8629741e18423170228ac38b8c7ca0cb1dd43a487ad0f5600648fc81bf038a1f2c3e3874b0eba10248328ad714be4c8c1bf9353084629d419a8ed117022c9c5164ed19da229d29a9c7ad0f5600642108a88a64711541e18422a3f306fc0e687950eba418c8fc8ff5078e20045718ab718b22b0a988c7530aaa1d62970c1cd00314a765ad83bea49f14ac2dd524b81fa06842dc5111830a272a461c71122221d8c4614ea59d4a2a7a910ca9515322a4477f8a92a3eb0f0c1de81c5084d47463318a7ca39f41a4165819500f9464e07b8098a31b45341df5183865a488285cc66925c12cb685c8b2d0131324e6498ad4a2d70ab41e1515d8f46104441044a5905a1292734c6c91cd1453e24e915ca21b123c2704c1f8cf6307a885d113230543ae7e290b78de21bbc11c9061893e01f2825c1010c9216e281dc2d50479407e6e88adc8137026c5574fe58cc636ba7cec7ff15c53d06547866315353cae5678abb0cc62aba793d03f12a93c6e4008ab69d4b4c443464e6588420ef217ed10b05fa396e21080189c9b01e403b83f101f646f43c9427d84fa115270eca110716297a04dc7251565026604c809a96ef21f40ed409d872e375c8b78b768137027404d80189ba71ddc2c187e69aa7453421084509a4f07ac69344dd831a1372693c5e31b4932765558617157130ee553861715692fbe5178a13172f092c6864b9390562de42274b7d903e2b82162c2c506552c965688a592562289a572c10100f925ee2ee8efa92e72a043908a1892cf178c02a93c692533e747c2491b8bbe3a92482d12d121123fe10b800b1ff60d440c48e1c91fb00f401f8c3913010bbe40f82ef104523b61ce8b9691bf1cf45df48bb8ef62044377852b17dd209640a864d169117ee29685b486e3028c21343238b6a16e4296865684230a9468940a787d2029a058c58d0b49029e8a7907e80933784905403987d22d7a012c35506a20624161893e80330064058401da5e6168a00cc0a70036007400c803912ce012447f83e3231a00945b98bf71cb5009600d801d003200e44b3804911fe0f8c8c68b1306462fdc01287af0f2e2c9462c8e0880933c6c0218f270e42006400e801b0072259c5c98f41071e4634883832f064620ac706898712f62414361910c807346340218f271e36007400d801900724a7447f4039904a006c00e80190bf625ec78d80431e4e1c848c688ed117600e4024882110462e7c3d190470712092c93c837b04821fd44f38371036e116442285a311f6185c57240498036007400c89731e3646340218f270e4224a45e2881f0f46007400d801911da00e420b8af504960e246418e5b0f2a0e9c41288cb10e217ec4bd88bb16fa1c245a880490fee3b342c783790962043c0268ced04e6084486740499e36010c7938721231a006c00e801912f62d441258709103e1e8c5e2804911da22ec01c88df0ff2279c256845908c2246c2d18def24962d9c47e4b7d92f622ec01c87f30fea1b2c36492a506f220fc05d89430b4a23f4305924b0ce645aa494c8250036007400c85fb12f63c6c0218f270e42463447688bb007220740dc8ebb1252411c1c4824b048231f447587f50d9221141bc883f11f602ec4a185a515cb18843374929a31a006c00e8019082a25ca48bc6291851240612588ea904b010c8c6801b003a006402488ed0072237c480882110462e7c41287a30cbe23fc42e8d2d0646173c2ec8ae4920346340218f271e361c8400e801b003223b401c90470496105420b88eb10b920968c6801d0036006447680391042208c5cf87950f2e1e8c32f8e5b10ba19a4336832326a623f22fdcf1b00863c9c390918d003a006c00c88ed117600e48238389049623ac2fd87f5065a0cd419c833718fa3d0447f87a325ba40ec412883f10ba105c086837a904b007400c801b208e17ec19a88ff065a3d0478d80431e4e092c390918d0fea1c2463e84ad1236174c875924f08122e122fdcf1b00863c9c390918d208e092c4758389104a007400d801911da22ec01c87f924f224cc1bc86c30d961b2420a840f122e23fc42e883f021617ec81d92dd1e8123ae5e287a10a821c2a2fdc0431e4e3c6c8c6801d0032006c93c840f11fe1024125838906f2042c05d903b06a617541e393bb249e0efc0ca85fb1ba61a02412cf1b00863c9c39087f311d6209423187090496411a475c7f700863c9c78d80c71aa6411a412cf1b231a010c79387f7003a006c00c88ed117600e4412881f178a208c3ca87a30812411c1c489331b5e217447f883f1a4e43ac14990bd1e81209678d80431e4e463400e801b003225cc120c7f70fe61c8463e881d24f107be3bd8f2a812b17d428787fe8087029c021801d00360064120890111fe34bc48283dd104a23ac191918d172630ec8238397104647442048dd703de113c431882e8087007400d80190482240447f8d2f11d60c8c8c68b93072e010c04a866311fa00545be8e6492033c6c4758323231a006400e801b04822e4c61d9047104a40ec1c58d31072e23b402188bb0072025419a8aff081e353c7f28b89162a23f47ba801516fa396a412c8eb06463c6c8c68019003a) (ReplayFast.packedGroup 6 0x1fd438083789d531624050854d1d514c3e10b92371e7d4b9e31e92e6a61b15b462087c3218e0b8c58a47278e4e1d8c10d8ea6a5f308d468852d78c564eca3dfc7bd0f7e1cc42b752d3814a3a8458c52b984b60762943c66904b61a3a858c669216142d685a8942a4770ccc06f8354a46f1fcc3fb8144a46706cc0dc9232a453174c88251d383c61af28e7c5df234b16e477980f2898313042d1513d958615b456d42df8e260b7a839d36120e5238e74988e2918701ac46147118e2244f261bc6c3186d45de19f92b882e3188440340f98e224c3a04cc0f9013105960b2809882d705ac04c40ef81de0262079c0f3013103c60788098820f05c404c40d181a2026205cc0b901310086010810682eb00840ba401f803e05d208dc01f023544b65158ced153143be5008a03128e283a86fca1f0c2e287284dd39b14f5416625c85db0b9d3f3637584e281ef1dec07b8a869f1715e425c84e0992716347c540f78ef62b543bf8fc50ee6324c7e686490ba23f1c779832301ee067404c916b15c63af45db4fcd99261dcc3bd8adb15aa3f143ae8fcd15862b7c38c909b1a8a127482c509b95862b7c38c85d320b3310454c4fcd8ee61dec7554c938ee61dec00d8fcd19262b0a7e6c77b0ee62b7c56a8bb70ee61dec7558ae300363f140f48aa915b61c6455b89ed135a25940bc875d0812426c5078c830cda19ac3dd87bd06123ddc57a90df162e0c3c15c82bb1456416452283911f9941661cb9058a1bf163430a85110b45426e3b9877b1d562b6c38c877b15c617642048fc503d21dcc56d877d0eba3af440f87bb0cbe157c8e786b897e303f43248bf09b9f426c55c4c939b9e324a84dcab315622ab45468797213542169148aa89f9328e447b8a66831f06640c7916a9f2f035c4a14ed395123b467bc88209d8b1fcc63e4c69846208325bfc663156124de5108663143d0bde5028663140505ce8e28aa282cf115417b844e80371d743b98fc5126e006c3bd8b7f1d8a00543bf877d18d238040b3849d02e5059e40087ff078e182c768865f0c06195c0b3836704620262634cb7f0ef61dcc00d89370efe3f143ae88010ffe0f1c30593af1f2e3b4432f8c691682180a700c4911c013b463ff82af168f4ed456246ed80362b145bf8fc50ef6182c9da817302021bb45a385b89d8b1dec3b9893725ad2ede91d8ae296ff1dec3b9801b126e1d745db8b7f25ae3b1453a8a6d14d21e5c38c87bb103e1a143ff4ec5a00e291c51d8a3f12fa24d44de8ec19906199c7d490b896ff2b6c5bf8a6e976f1dec49b875d1486361456f4b7fa00e290200dc77f24ea3f1486b86730036180c2838b4182ce0262596d00b01ea0d8a00dc0150efe49d449b8fc50efa1dec3b9875d21ae19cc97c90ef0e9a180c00d86570326063c86f88311f8e2dfc5db8ec104622d042af86b90bae2cb2760c20d246a0c048bb930c976f08ac9694b7fa1be20c499685d90d72157c2c48b41073a21325a0d23723fe3b047688d011682285c536879722bd2d0647b8a2f14262edc51f4b2d80462d047cb91a5041e4f4c8ff92711a0237a46408ed2926f2cb43398b7f165a3f143ae880102d20f1c3ae8937039a330c5c7cfc90fc200625bfcb8f0ef61dcc5968fc502d21dfc56d8ac315be2dfc554912d0c0e1d341e191d30b822e425bfc9ad15c629144b2865f02f22dfc52e838521263b14305861f13da25941d38179150e421415f893ea10b291452e8385065a48a41aa80d727b93b16196868f0d1a4db42b28f23057e460c4e54b7f8cbe29744d68ae302f20cb41c29011150e283c1a9909301ae4f74305868f0d1a4db42b289ca965b3f140b48b2d22d606843014b2d9f8a05a45bf877f0ef62cb49f2809920c6067c7624b8f9f8a05a43bf90850e9a18247e281690efa41dc3f08285171e0062842d085250d4f9659685050c1206540b8807d09ea02629f1c1eb0bc61ae28bcc5d722f14f86080913e814f067c689863d01f20b1c0534bc787e62f1c409819f1605166e3f987ff0b361b729efc52f089e11340cd82d100f90bde17b9180a7bb079483353db870a0cb46d8c3d31b6220029ecc0fd0c7e16e29ebc20704b92c769c383eb163a344c40853d5811602343d2505987e2112a790c19d05a60d7c1fe4791a28a344c3c8905886030c0412f430d861a3c8471d525ba4b628429e9c9f7142223dc4fd53d182c20f129e7c20f1d5d49f60b0828524fa0efa9e6c64b16f14f2e50f858d143936b66d68aaa81ab035404c535f94924d7c53253c794ea0cbc523537da6fa2aaa9e1cf2906c94eee1f48957078603440c880a6a77307ac4168454a4071ce490153ad900617c41e3815307814de629791ce9e9334441fa8f48a6e70d342d3532583d6178c36040398ef6392499280389efb0e6c7be52f58d1e4bd4346535387e64c8e415881a969f20545a788129f2f008c7cb52638dde125403e4039a75a2062009c0390ef6414c5af801303424de207ac0f5013147e63c89366a0cb04141b147c7a4c60d823e2c44f08aa0bdc195474b96721d2629581ee8a6f351c55c40ed825e04c405d80ec89bb1eac3d68018884703941c887630846169c5e987f709b9108e07283911ff61b6c7368359031a3f2a1b8c0a106e107163b98cff0eea1d743ca87ad0e961eac3e287c70f961d2400c81c5037e47e48328acd15aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9413f8a9b204a2b146288c4905c62b74571875f1a8e2ae439286cf13e225a485f86dd189a0ae423984771c4a28441348a751ede36641c98ae684d3083c4f889b107ba2e1c1b3837f072e035c5168a5f04d2423c098810b03ae277a13fcadd00362b84571875f0e4a174c62486dd08e631bc2da412987aa189c403401b959e006c13f81290eba2efc00a8d0b093a1bdc46f8ae30ba610746a2865900f6148422f82310619117e586907b04750c362e98e25083a16ec6a28057013201f425b8d66825309fc5678ae300362b743b3876515122b8456289f112d226c45558b4702521ee41868d8d002a2b5c55c937d2872250c33285a30312214458b88c12092117a6c6c33f15561d744f8896913621bbc3788fa508e6126c2488231047228b42d185ab275601f43f987f726fa163c40180d702f22d0489c8c3101aa2b5c3558a5f0212091c1bc430d95c22b8c567875d168e1ee45628aab097e1d9c3b289f112d226c45238b0d1f8632dc86a8a111862214418688751842230434a8d8d0f6a005422f86ef0b56310c24880d703e6041c4f5c07501a91ee638c8ad682532b1456e8ae100362aac5a38ae304fe1d9c3b289f112d226c4346868f0f721ed40e889eb148e45f450891e925ea2144460845f0b4616ac3fb811f025239e452f445f897e3a5c22f84591de145f6544801b04fe2d1c567875d105e01141cc917d08e61bbc37b801502ce0f1ca1c517d9556168c2d585db26fa035c0a58e01205f45f403a49eb958a2aac4b489f1097e3f0c86a868f13d637f40d588e914bd3f0e07285a521aa4842765c41f05fe13fc9a54d8d95562b8c55c937d1286198417885a30ddb116c278430d908606b4765427f95c22b1454d8add0ada1cc4544882f00362b8c13f8473099e132456787670eca1d744f8896913620c343fe8c7b0d2a197c2a081ad030a30c4428884318422c54445888303b201340938a2d0b562aac24b849f0a6e2ae456b824d095a088c663883909e239b42fa815920351b9e1968a5e8a6f4904089430d80362b8c567875d2872044c1868b4710050c36107801b158a2b745708a9b28722b3c544882f04fe1b9c2b6873108e6133c3ae830d041e01345168fa50a6d0c365448ae114220c3429bca472046297a186c39921d60fc47e1427f959e2b8c3b387650eba09fc6c68d0a84ff2b145708a9b0ada1cc45678ae313e225a463d869503a206b440183c7030a214442188c11106076429b8aab0e6227c44b489b10dde1bdc107827f145a01344dd84cd0a820c3229bcacf12d2166424586ef0dee0134516827f84fe09f200dcac515c614dc567801b0dda363600a86ee8ddb20bc5448ae115ba2b147ce8d0b168e125c24f849d15361cc481287950e622b8c62883090c161bb408987531b1a082416382fd00fa40bc5a086030cbe2f5c0e88d3f03455106363905ca87f2234111543d8ef62d7c45d8e491022403c39e8c148c5f18bc639543b9086214443d883f08b60bc249fc21d0e660e3c49f941705763f648f954399a16200c5715437830a06240984b0d961a29d2a1ac023284d50ce169819d00f94906115823500fa2d0492051c59dfe1d7c8e287fea8632acc3318abea85f15fc24d84eaa85b134c0a442799d5e1dec79486ef205a126c24880a304f2509aa15c49d1749359e29384e2923f16e42da80fd1606359a0e5c1cb123d2e4607f8b908f5f41b43d7542983c6354aa13c7530eb215542844dc79b8e1eba812cadd18822b1239ac735061e1d9c6284ae7a3162b9c93390252499462e7558ad4a04b0cd46a785e719623d7c3af8f271002401c1e8902513c2268456b929b0f3a24cc85c826ca04b0cd477f8b9b0f321b0c4d889f11a822c5c42891bf1116409280fcae724ce493473d901f1f5e2bfc4b48ae315ae32c47af875f0d8603e46a087bd100231f48c55425988a2bfc9c8542381ea03525c7cb8f165f05bc5974f4d87a63d347c7542187e6507e0b3836097230d9411c8b9106c550763dd87c305720b8c6cc504381d6002c8215051a0a2506668983f928314146a0e8b7b02020fec828541da83e507437b835f1031507e2de941d893e4daaa0ccd13047250641b3541b892e1bdaa0ccd13047219445bd85b30ded505e3b18b06812701ec3c78092a82b187442850498f364122a09c07d22261adc29285b4a823294430b8a4ea5070c14941540f83c60062a06ca0301ca2a72a05cb5b0b75502630b90b4a80f12e4274536f8c4e200a886c4b72219305e25b848f182d3e4e7508cab1f2619a49698b150c4e23649b74f9398e23e4c3495405905a0c9c7c8c5851f21369e30e8da6a8073dfc88947d583c620b43ea85831aa53cee2c684831e7550060f0814ea6374b3c98d53ff8cfe19f400c53fd864a444a7eec39922de03ec7ee844ea7f7178c82053f9a7f2070c00f53f981a6070c0ba53f79862439410f86e49edb208c1778b1503623db2172cbc50f420b929fac4830e561fcc3708c2d043a087c10b8e27108e30c428d85150b56133c072804ea7e7318c03a53f184b6076a951ca3114e2292468092a2a7df085c37053ed870a0cb449953eb8f422da29f4c6c30ff22e6c1a18800a7cf07ac41688eca7cb298453883850716487c518804513f53fa636a8fe8a7bb036c2d353d38e3a4ebe59387f518f94e1e3068ce0a2c34e1c8b090528e03) (ReplayFast.packedGroup 6 0x3d5428d82030b3209dc2f3861d0a6e33941ab802b01ae210c6b9886b113a410c1c88c511bc514de13b83cd0f623d5440190070a361ad430e802d1ae6227463a81590bda2234421886b040616643af832f067e0e9c3fc889b04c617ac8ff8ee913620eac56787331df20d4c23287a901ae410c3dc89d7153509de1018599079a200c803851b1eaa1ad419f827718de00b429b8263071e3ba45f4868311dd14de13b8c6f200e1d7c1e688031eaa36aa13bc3a7067e1ec4803875d0ebe0f34401860b040616641978ab5159647fc13b80150dde279c24f8f030b8214da101c6b51b1a25843d88aa71ece225443a90d515c230ec1e68803200e0cbc2f58d6706ae167406f890d0ff2080c1d74d8d98761ec4803875f1eaa0f344018c6f1b1a2aac2f58dab9ace06048518c7503ee18c444c4d67805a401c3af83cd1006146c7aa86b5065e210c6b98bc110f6223444e87f9044631d40658d669b1b31bc01690070ebe0f34401851b1eaa1ad419790d51ece35cc43a8895111a31d44868353071e088c0058d6783ee4bda486d0d5079a200c803832f0b3a037c3fc815d03622432637c3cd1006401c28d8f550d6a0cbc19f8ce506ae0e44015818b108635cc43d886b113a410c2ce80df0ff2243491582038822104c1019342921b4c645ec890d040530ee1e687b11006401c28d8f550d6a0cbc2f389470c3a30ec55589491322210c6b9885110d622742f58c0b19ca0d5c1c8904298170f34401861d200e146c35a832f181631ba690cf132631342e5598947154931d61e6832f075e428c1738f1298df2f043fc4c518c163f1c61d4af99352258457c4c498e76420a605c5ed198e07dc8514bc18582462444d4b0d893e40c2583cf13121b022c0ae46b593d20f34197890d0d692b9e44c8f10900f1d7c3e146b580c20174040808300be01fc35a922f100e27441e690071006182c2dc85bd08e622c45a986d90ba632824f3c0d7257a0d5a486c0d712191ad6803875d1162201c4e88b530d6a083c239849d0de21c3c65049218f2e1f02403ccb713d20f3419788070b3a24364588352900f201c19783cd0c2e401c3ae89d50ff2243406f8357041e1b4c4ee80151cea1be2486c32f0ff2401c040807f00ba243443c889902ba080c851490d865e1fe402f83cd1116226c67288b1870a270244dc6d31e3d201e30b89f1200e020403f805d079a0cbc1c7829506a64c645ec80df0b3a05743fc887b1136080a3dcc49d0bba16ea3d4c45d1815184e30e88028bf31b9436f84811f1e3f64a1b82bb186115964158e0c8a230c7c41681eb2772114c831918e89cb2aac571861713e225a44d8801b0f6242d223dc07b00ee196a178cb170a1e146417885a888bf123c87985ba87b70c7400c43ab9e3228b21a2ca5f071228b219ccfc112960d9a171c34518cd09fe6b5929e84cb05bc59541d38aca1984346412995c22b74392801b15122b1458386dd041e11cc09481d30abe15b42b28a9b04ca0b8c5238ae115ba1c94544801b07e60ce4367827f06c20e5c272427f895609fa19cc39906c10b8e54d8473041e2b8456289f112d226c410e8217145a0b8c2cc847d12421694590883b26fa212402983391422015422c433983ae117a171ca2d067e2a6c2398725158a27c44d88aab05c6179c2e9841d0b76344c32780d706420ce450881d723ba0e44332813115ae014c1d58d2086730f6c02a84ab0b5d0b8e55c863d210e2f042f0865f23ce2842132cadd0ada2a6c239860b0c46107455541d382f22b8456e87250dba11cc0e9860b030e184c311869315722aac32f908704ca17546d5426587e644fa0e9c7250f761f0c1718067160e083c4f8896913621a5434681d703a6431c508809115ea22941888fe1042a291c1f9839906d203fc8b88ecd155504a656e8ae10e4a2c1c36e8ac513e225a44d8812900d6145c23d85111c6a4bcc34a87c3218e06b417189cb10ba02444528311042a0e4c132883f14be0ce4134c10b06f104a65708add0e4a1b74583820f00362a2456289f112d226c4094821d042e087c516941d186221442b6884b00a609a455589db1c4e31d222fc391026111662ed801509d509a62b68a9b12d227c442888c108e61c942cc848708b217e406b826914220f6c2f083211a2616d21edc39d00aa0a1c1218bb315ad09a61c88969136204c40ea8f2307562b5a094cadd15c21c94583820f0dba1b3c00d8a89158a291c1f9812904d2116413fc361072e3112134ca5f0b321c944f88969136209a41bf8397073228b4508821b13be214419c810b11820de4243826518a109a610783f314be166439289f112d226c41b480d701fe09a450888511182121c2b6941d13be042c847426987e6083c158821b1a2628b41cb93e106d104a600d8a4715120fcc56e8ae1160e083c094821b21ea28b2094c7250dba2aac23e8a47160e083c3fd8ac513e225a44d88c3110a235cc58b88b107b604a43fc85911c4e277c0fb8a2d283a0e5c2b28b8714be29d48df83ac825325a44d889e714bd006e56e8ae300361d7c0948b471f3904a656e801b15c61d7c5708725158a27c44b489b104fe2a6c2b6902504d2291c094845f217e3f84626941c88bf1c943af8c5105c61b0c6588f550c4a30c44218d99121a3f64441821d0f5239b404690c703b22f5a134cae315ba006c3af8a8915c2)) (q (ReplayFast.packedGroup 6 0x146c13b82c1005a1ad41978843178221ec3fc8085082626240ab800700164d3a042c3cd100609dc98c8bd903ee0212044c005150902162f68006800b080c002808904ee00b435a83cd200e200c160851b010a032c98c81f71e2e401c1e688030a3609dc160802d0d6a21444d4832f1782302c00387f8819709dc0169007079a200c28d82c10d6a02240028085108622a4435811d065e103c14a8bc1072a0d4c3fc859d119d02161018ad9079a1fec197833f074e05e4313818117d22b041d7837f105a07ac2049016800b0f341978803071a0014313818117d20ebc204890c800b401c1e688030a3609dc160802d0d6a0cbc4218d7310f6227416e808704c62f043fc800502ae001c00581f7075a0ec4209815c800f09dc80382c1079a200c28d86b5005a35cc44e884310f60cbc78880cb02ba022c0d88d20800b0014042800713322dac9b142dd84ee00b480383cd1006146c16086b5108621ec618838d01120cbc19f8683105a07ac0aa8bc105ba1fe46f488ed08124c645ec81f7019617b4477815d010a389a1c6c3cd04ee080c197833f134a17ac0ab838d157e14dc86a82dd069a4b0a29bc203067e401c1e688030a3609dc160802d0d6a0cbc477818b25850e36101833f200e0f34401851b04ee0b04044811d005a1ad41978ead1b52210c6b9886b113a410c961408984060f34197808915b2269450585eb02ae0e44808853681130f34044838d010e098c432889916d626640ab4899879a1fec4018d190b32229c501486584ee083c44c85e7071a0f340448803200e09dc43291df0db6279c3108bd31409279e1e68a01114f0e4429bce570a6d219604490070bce0e340438263079a200c28d8277058200b435a832f0b324b6c1a98be9108635cc5e0886b113a1fe482180c10a6f401c1e688030a3609dc160802d04061ad419783911b46210c6b988ef1e2a21ec44e82171e2234b40ae438d8112401c1e688030a3609dc01686b5065e378c56085e71b520e345e087f914b609dc0169007079a200c28d82c10d6a210c43d833f074e345c065815d246636ba1c6c33f04c63ba2044c27704061ad41e6832f0112229c29b8a0d041e08745658f33071a395c6d188651972201430d8ab511331dcc0894865843a08644d48683005a00c443288ef1e2a201229bc8a7141a296c1c188a7141a0f34197835301ca395c6d189a9011214dc3418277005a1ad452d8d17081e4c640fb82b313ce201444c885111de222c41f85ed04461b143fc4899879a0cbc35a82770a6e02244538a0d1b46395c1a980e5154e296c68b840f263207dc15989e7100a182c06b850b0c362b9c43c8899160d2b9e4d4802d111620fc11184570d9e44524f3ca29064e26a4416820f0eba420ca02805905162c240d289e70ed21bc456549e7805a210c4288bc110f620fc3fc859302b9229e1e6880302aa4b6c2a3cbe905bb0cbc35a8277005a0f3440190070a362f043fc82c11ae6227434183530b3a23bc0ab85ed000e3c420aac277200e0b041e688030a3600b410186b505b902263418277005a080c35a83cd02aa401c401851b0582022416ec33b071e2fa478a4089811225d40ab80151405055e13b900705820f34401851b005a1ad46059414811309dc80382c1079a200c28d802d0d6a0cbc1c890111b46229c47788510112302a0aac70f04ee00b435a83cd065e26a45068015156a055c514873b0e7e2b2c54b8ad3043e085c73486c30ff23134663815515cd055e13b8015156a1ad41e6832f043a0e345658da31cae1ce44f38a9715a6186c40285150a1e055c257866b0f42151a0abc277002a0cbc1e6821d15962ad435a838d1cae086401689a904262b4c734883f11323c440ab883b0e722a5c026870f1eb6273c57c931905ba09ca4f3c9a9005a00c4432ce6915a514de416857d0a6e1a0c43280a104ee00b410186b5079a401c401875d0a360b0400a8ab50c3a3c5426e821d0fda0c9c51448658a6609dc01682030d6a0f3480388030a360b0400a88650b32229c4ba8a030c3a3c54428821d1815229e13b900705820f34401851b0e1e00b435a832f0722368c4778f4508260a54717841117824d844e3486584ee401c16083cd1006146c01686b50ff60cbc87783912022368c4c88a9d1c5e3d1229bc57d105a401c3ae87ab0fcd0d5e0f593b9056f15f45b087ef17d6418c7fa4277865e0f341ab802b04061ad480388030a36062c29b86cf1e2a0cbc1e683571006062c8038ce5056e3d741d881b1017a219430b924302ba21e4453827715c2103c4f34277865e0f344018f5d10ca1884204827719ca243619f8de9070a30ea432c32f079a0d5c80382b7076202f47ae81b10812200c0c5827719ca0cfc4868385072237a4075886510ea05745b58c3b94a6292c9f392da93cf0a541ca490d865e3d747858ae08a6f0cbc1e683571006062c0158ce50a6e1674060890d01d60e441c18a5a921b0f3440190070a361ad4197886510d621d44218f65056e3d7456783b1082617b40ae4537865e0f341ab88030316401c28d802b19ca1ad43fc8537072203644d48acb1fb23b8229bc32f079a0d5c672833f0a6e22568668aca8a6f0f34401818b200e146c01586b5065e3d9479f88431ae621ec435889d20863c4430b890c84ef080c1e68ce515b20e1452c42038d6a0f3419790071006) (ReplayFast.packedGroup 6 0x2482039c3e300e64de440948658106020403f806100ba017c709865f1d6a271c4f886110c4220845b989d513a21e5497489e4815727344e080430d6a26e40548083010201fc030805d015e017c4e480ab136a4f9c4f288ed0e623ebc4de84cd065a0dd438189c68157270402186b5137202a4041808100fe0184055805d015e017c09880d7138e27c438f8821099a1c0c1ba832d137a0f7459e45478f2e1c643e045378e7a441227bc3bf05bb059403e4113822627c2165c0790106020403f806100ba017c7e287810eee48bc4f6854713c9044e041808100fe0184055805d015e017c4e484f713b21a4c75a865f0cc6207430589d5002a180c0b48601138e044c165926082271804301816902de1ad44dc82dd13ba044c37a823525190b7605680af0e261f0416e89e489ef27044e480430d6a26e4041808100fe018402e805f0b0e27b427b83c707ba20044de875d065a0d441078537245e1d7c36c86db13ca501465045378d6a26e437886f70e1e1cf429b44f79392161c4f683bf077a054c454882d13ca13dc9bc819510c913de35a89b90b0e27b42a389dd1a5e26f41df815311620e740f5844b15e20c6c57389d1174e24944ea9067165e01f400c867509ed24964e0832d01060184492805d00be185c74f858d0b462c8422d896d0ff21b2c4f04ae78bbe279e8bf80fd221522a61df89c90b0e27b435a89b91152279c4f2854713ba34bc458839d1e5922c64de8043015202ac4da8b5b116204c24f3c0430d6a26e405480ab064e4f9c22689b5072e04c44de8b5b116303947e389d091530efc0a983bd1392161c4f686b513724de40ca886513ca0c9c1ab845090cb182c2a389dd054a444c93a807d13a227542958fab0dde20743878fae8b0f20ac1f191ad26f22052021c9c9008627944f889c1070a0e2c4de88a91369151e39285468087010c45889bc8087010c4da838b1381010e4f389d910ca1ad44dc8045139a0dfc583916f008627b4573872b15f2277411b8f7c80870c9c414813d08aa48240f281df0b0e010c5dc918e960f279c4ec88650d6a26e402289cd064e0dfc03c8af915ce27b41f988290f16113422a833d2412077c293918f00852be635a89b90e1e1cac4ee8bc91f492b9e05580af19421a5423986211c4a2742432c6b5137201144e68083010201fc030805d00be34bc96e922f10ca27424f3c6b5137227041c2838b137a26d44e481eb11da0c9c41693e7067610248b7858313e2257c4cfcb850d79257e2978cc9104123b64f889e5115322a43cb89e091531ad44dc8045139a1cc47d748a7905a20842048bdb03c6137244cc73b1775219639584831941201e07f90fd046645fa402cf4920811ee632f93388d6b27a435a838913811ad603f808100be020c02e8061138e02b405489e90e424da22f6c0e5181117a624785b48a8f02b405788068a6f11cc65044399d5e10e48fc877b0dde3ca413c851f247a344c9b54439933e17a21e6cb7917ed0ec61648d10875f02a405784cc87573ddc188439590022d2c2cd83d1079e51047d6438d92be1a3a1abc1e30d5e13748fd433b87324ee2173ca75000a291a16ec5051ff20062159c2ab083e0ef214ac2a5078509de8f6836283ef04b40d4813083973b2c0e584ff0a0a45341328018839741ec0e54181864201f20abc07d22262e8a065c169171d022665f85b4800f2f243c48d5e800b00145708007079a0cbc1d5835304ee28b472c833b005a080c35a90071f42200a003c005000e032c54440078112098c0028277005a1ad41e6832f158a2dac80388030582146c4218bc110f61fe40428007001607dc96c40cb800a2b8419f922b0406001456e8277041e0f34197835301ae032c56781571422039455581810b721cec3248b42830300141e6832f06a6055c50880e50ba22aaa0abc203000a2b740658acf0e760f3413b820f065e0d4c06b882d064e07ac1ce93e706ae0a2404b81c90bb2052a065c005079a09dc107820315ba0cbc1a980cb017a0c9c04486b5043e085c0ab818114220e749f382890812090c1ba8a5e83030cbc35a8277000a080c56e8089042e0f341a980cb017a087c0ab820f15c20a5454d8327005a047402c828b0486297c61c8375021a102c0c0429581ae0c9ca02873f0eba2ebc4028a110c16039455587b90bba2b3c2df847322662b5a065c3cd065e0d4c06b80890406001456e8ae104ee1ad41d790a308120a4c0fb82e705664f9c5088e5701ca2aac0658157052a50143dc85dd0eba2b3c4028ad70c16450c899429583d210249f38327005a083c54d805905220a2c21c8a5f081a17440c08acf22162f2416c4181848626c43958ad7248a2eca0abc263136200b438780150e761cfc55c8acf052a2a6a065c35327ce28440728aab1cae035c416832704c626c4016845101962ae40c08a9b02ae1c3c39d8acf052b2b5c41b8e69189a2c2a0abc20f02ad0606a02906302a9055e2e88157280a418c8204157905a0c9c02c8fc70c92418c841879502ae2d0c567415795c230dc56b40cb905a0c9c00a8633056e032c33985d121b905562ee9040819718cc4168327041e5014841805905162c2433b85d10d7502260028ae1079a0cfc401922b17d100160658089079a0014401833f1bd6021c0aa854681970f34002880304c6032c83e8be88197001480383cd1006))) (q (q (ReplayFast.packedGroup 6 0xb44529890521f6293c1cc811d25a202d452c892514a2005448e4925937e250a48ec5ad071243ec16892d1073232c452a8571a016249205ac03b00861a3c34a85390abe24e425f87b12812294400a8a5f0cd243c440190ed058615c446c88db162a2c5c16d8189208e16ac25c80b4920b16b41c482d114a60f1c1f983ef14ba24744828b6b14a124762d6838907e6297416883c7274a200a168c1eb0bc6247416890fb1ada45ba168c91d0b5a0e24168882d12ea29444bec1eb0bc625e48b786e912da49324bcc57f0c6a1ae24bac5ad0712293c168882d0bc61ba452e8617249a24742d683890bc61ba452e8c6b12db178c0f5839906c20d8c11c823101e24cb424684b70afe11c429086b8924b0d8c70080f0923b16b41c482d1105a296452f865f24e6207a432c49b24190b462d683890bc61ba452e8a5f073207ac432865f11620b4452c9041117a23b6636844e916303fc87d83ef22fd0b4601d80430b5a1ec4432838914be0e642f186e914ba07ac49c804505a245bc1ee857f243e1b0431a8f9f14a10b4616881670f8a113c94281cd208e153433a847b0d8121962f181eb008a0e6435f93370afe45bca0f42d188aa0b443e2480588f61f12381c1eb07321aec43293250cf215fc00c916f23751bfe11c83608de7161480185110ddb19e433d80188dd307ac022839910562014a1045ad808a16841cc86f3116216b45158bff06c2440c06b822d00fa1ba458f913e8dd3011438186ff0a5214bc510882b264916b645886e90b4201145118a1d023a289484086c311da28b477f82e5144e1bb401d8043144628b477f8a271262200c3ff82c30eba318c2d681a5142e0f4496948ed808600ec50e8931143e437c658940891631bcc1cc836301e2035c02286e90de616841cc836120de40ec5878703a796287c50e86ff128616945108a2b0c164d4a37fca1d143e4f2c72146e9808a1bcc2d08a1d07320d841b182310472035c07d80f1265a1bfc90f8703002a1ba450f93cb12861694515860b17951c0e2488fc50ddd1bfe1d3877d09fa3ca2379c5a122de01141f98a2b078e2874401860b0c42437c51081eb0afe178c85d46ed8c161884510804183d64fea01fc3f328323daa01ec731188100ee4d089a9136200ec37f89a48077260401d8975071600f44bc8721116100f6376899d0ee62f84381403b930200fc020803b070a0e244be898912f20114490899d259e2eca01dc03d007625e201ec041007e34344ce8981007a30e4379897c90cb19ec8b946ed808200fc686403b8e421bb401f803b008209cc37f8bb30e160c244d2899d0f2a1dcc3f487ed0e7226342af84cc8e0725f41c8803f007600f40208d0d133a1bfc09689a501ca1cec3b9899118ca26345d2871f23dd1bce49089888ddb1bb438189a88ddb23b401f80410dda26244d288ed10ca25f401f803b124225e448e8925131a1bcc107823912da2e94248849b00fa2cb41bf827092db21944be8925131a2624901916e8de724944c6898910ca25f4379896c923b010c3678989134a20a44d689b1105a266448e8739002a26344ca86630c2231c43ff88031c220b0c78a496d90ca25f4476836113020dfc458492591da00ec02091eb099524861cb8b7111fb1cec11b83f1168523b64c4886512fa26a438787190e3e1c8438989a5131a25e44ce8237072e2dc4379d16f0f0e1bca458c03f007a448c9b048a98ba63d62432c9a911fa0e144c0440396360ab420147499e0a08d4689470393621bfe01f80410e32483a376cbb313391ad619b91c685e3010c335866d213e251c16186170b1a2bd446882f100d206240bf85a90dda17d2178c04310ee163417845cb8752208a2c3cb4101a9151e5328a73128e299a1d7c70f0dde2ba2165c2ad054a05ac0b084fd00f9044e04f91f4822304443ba882916aa2b2c4088b5f11762de439d85210e9104463ba882910260f8c5388c11156a20a47068aa70b1a1dd45aa8a4315a61b0c70140af8e7e420a056c92324d21d4a055c75f157502a63148df4810b010c014811100a5020e021802900762c62021c04313d102061f18bf680ff0bec3a9407399de2002030c5d32705017e3228fb280bb0c9c089404393e2272403989c500fe020402f808300ba01844e380a9139a02144e889c1081e02b44f2833500861ad44dc8aff1bca1e5437f93c50ff227642c68eb513aa188460889ec810b1ad44dc89c1081e02b44f2873f066a020c040807f00c2017402f85d30a6e48bc36189c9064e2e2c3fc89ed010a2bfc4de87950b960272054c07f0102017c041805d00c2271c4f889c1081e1c7c0218aff1bca1c0c1d7407393e201cc4f280ad13c101ce03980a9139a10244e489f10106020403f806100ba017c4e380ab13da415c60889d913aa198c70940ab81562722054c409139227c420f84210032272435a89b90152020c040807f00c20174057805f138e1c7c05689e5064e133425584dd254a151c33c857d23f615741658cff0e9a45347db84a48a8f276495088651712197c45489ec82270e7459d4073822601ca056c0ad015e151a039c07f0102017c041805d00c2271c4f889c900e602ac4f6858722ce27649508b890cbe22a684689d481571ad44dc8865104227645b98795278a2792039c9c9015627644e6886513da01cc41489e513e2278405680af0e3e) (ReplayFast.packedGroup 6 0xe6408e848d20160acc22081170032107c227844b063e20ba220c14b01f611021ddcc5304790c5e1dd81e500fa2474022839908b2006c41783170cbe208c2049280862f1bd426883170e8511660ef804905a202c40228399023a1ce41928459089a135c34080190dea107c272c4ab0565135e25c86f506c20b5426b4459864a02c402481df05a201141cc811d0fae10d43e684590dea1a042a98361058e1d5a22cc7cd0e7212ac25c82b30032246414e825d060d0eee022839906c24cb416382d504720b343a183bb08a90ad613f82a70812208c2728ab8854f113c3f1844a84ff006c41788ec809300541cc8049056a45bc2ed891d04ca1f74153848d04fe00642e585a108b2263418f844b060a4c244c7d17500f911663ee916f07320d8c9969217191109fe2d0867d04fe4cb2153c5db123a012415a916f04ca1f742d083990046402c25384e108b20a9a3eec1170cfe173a22cc57b0a9e312a153c58b0032318c18f87dd08a909962ed82d1016201141cc811d095612dc00a848d20160acc13282a6856b012448e85db05a202c40228399023a01ec15a882f131a1f141ee8459095612dc159848d002a402a246c0f100ea052a22cc0790b9e48146918cba856b01ec2ed8399002a160415a83dd04ca172c15393ff09c214ac94642b58b0200542ed82d1016201141cc811d056a052c22c84e1095612dc81782b288b3045c246852d27e50ad62c080150bb6047490182b30956138428f852b254d0ace021803b22763114159833515fe36bc2078139126615140058dfe856729b45358b97142d04e6021803b066a2bfc6d7840f1c7e3ff449985451bfe0244061889d0569012648e839903ca077c0248139096e0acc0a080f1131e160422c852d18c5263e8b7844180fa08b41b042b3873249540ef80150566079402283990972006418f83630b8e480c4cd844119aa3c243014139802a0acc0ef85db073204e418f898f0b0213a427081410a5a1fc42208362931f07942d0839922de197403e83630bb60504273909908024a9a37ac5db0b9e04cc1b142b383be0a9c1598139a7fe00642bd8138854f0f7425b84b90032107c3f083bd054e041a024c1df123a16841cc882f131a337c09c84b90092266400c41398bb6173c00a813909d101261cc891d03be0b44024898d03ca07442d0811d0972005400c82db133a0d8c8b7849b0dea263c377499d808600ec00d82af008e16dc933901f0cd20cd4207918b21e243b45ac8f6f1eba3c1a4c6d3ff0cbe2474417839913320abc00d4049905e006c2d085db073205040998015131a197c9ff8049095612dc078900b1b5e4e444ccc3dd2195263600a85db0b9e337c25b845901e2402c653491d8bb60b44022839907e62634608899903ca077c5ff8141026600544d090590b9e0d8400c84ab178e24749eb8435089241bc89d83bd133926862ed85c7009126661cc8bff13220fcc1cc8361008a03ec48e906f1822508458f8809045a2c3c078498d87e616844c6899907e6176c022839917fe0d840a08133134212e482c8de10a9a138c3758742934326641cc8bff02660fcc1b081df03ca01142d085db05a21a0400c85cf169e12ac25b843508924f5c0788231041244ec83f899d860e1e54a12499993320e640229421101226424ccc0450b420fcc1cc881917fe0d8407d86550a4e14ac29092eb0bb612e427084e3026a41643a182311b7a03c24cac0f106c50b1617982c493230fcc881913e931b20a48818b4e931300ec1778c71279125f62d28e29153925d6559861715492496011910e92132ae45718aab15ba2c8c5674905852e22c61d683b302fe06ba374c409103a381c22542b387ba0aca2e5c41f0ae30ef4179844a85a315c4168867305a215c499c897c85a32944458804305a229743748803078e43ec527858d12720cfc32f85ef0be2297c2e59396916300ec0218a510ae2178c1688a5d07321ba440183c721f6293c3ff81eb1272011419f88b108f624148018a5914be1d947cf91390312250a482c5850d5a1f12458c03b00861ba42b885e303d60b4452e8399127241049f18a590afe32c452f8a551f3e41e452446e98ae20b4452e86e914a2185c4588a4e8dd315c42f181eb0c164104339897c8ae30b442b8860b12124e922b8c2d114ba200c1e38a5307320b4452e8045142a43ec52793a50dd229644928a5121e21d7c52a80150ae11ba6529803b0086293c49c811d0f6250245288a5f0b3e200c878875d002a2642168c3f307320b445288bff21f6035c52790b314a616b62f186e885a301141f989888163176c2d6838905a201141cc890521f602c44ba8a51131a30441c48a5314be0054527811d14ba4e9487888030b3e1d744c8c36301ae16ac23985190dde010c01d82c30f6224e425f8a5514ae43147c9825b222126361cc8989105e507a4c4c39917fe0d8407d891d20de44fc5818b0f163e260611680f092eb16b41c482d114a643ec52783990c1a16342d2892514ba02d606b8bfe816316b41c4890521f6293c1cc81e5016a29745ff80d712ea29647338bb91822206c528860b016125d61cc85ad071202d452e8bff01ae0b44529890521f6293c4ba90b314a125d62d68389120a0e6405a8a5d06c2083c5ff814103ca297c00a8a57123a29544c18bf91e6d24765bd8ed6816b077c0e885ad0712)) (q (ReplayFast.packedGroup 6 0x2dc63cb8f770f79086610c83d320452dae11482ec96cf41dc3f04b55831a1c0a5a7cae1159e470456b4b45a5b60d4259ec11901a90e066f48a290702296a59dc2311db92cbe8108652964b422c96e80ff249e2d12591cd9515452c7e1388273057226924e1c5f10bde36bc4e14b1b8b96116258cc483169a1b7416089c0962f151c22c4b15a22617ec03e4b0f944a3bfc5114b0b82161c0235ac309229a11321cac49f229900ee01d86b48087010c1ca4b0780862f0257dc0431e2917e6021803b0bf12be60218dfc8c5f010c01d862e95eb00ec021943a927f010c01d893e95cb00ec02193f493e3010c8ea49ed8076010ca0449e9808600ec7b649e5808650724f1c04327ed009e01d8043004d278601d80432091277e01d80432619277601d80431d81276e01d804317c92766021803b25a5230e02188c2884700ec021842293ab010c87249d18076010c8c848ff808623fa4e7c03b25e9273601d8043217100c6021803b0061272e01d80432489272601d80431f952716021803b26f5270e0219396804b010c01242df808600ec16f49c180863eb24dfc0431ecd1c460218710937b010c83949b9808636624dac0431cd526c602191f28d5700ec35549ad808600ec7d846718076010c33848f1808623c24d4c0432035269601d90ce934300ec7ed499d80763152136c043007609b24cdc0430076310a4ccc0430076308a4c7c043007646fa4c6c03b1fb1260601d80431d3925e601d80431d0925be021803b1f3d25b60219138924f010c89b491d8076010c6fc4919808600ec82d49098076010c6f748ef8076331a476c04313c5238e021906a916f00ec02189de90bb00ec02189da90a7010c01d900090a300ec4b748458086249a421c0431ec120fe0218f749077010c78748398076010c77e483780763b32402c03b1c4d1f8e0218e768fbb00ec75f47d7808600ec47147cd8076010c74d47438086376a381c04311dd1bd601d80431e0d1bce01d89ca8a6b00ec02185348dd300ec79146a180763d5a34cc03b008637fa008c03b00211a5e01d883a8ca700ec41f45cb807620e22e3c03b00862bd22d6c03b008621722a3c04300762c52273c03b00862112272c03b0086214a048c03b00860242270c0431085136e0218d7280db010c03644d78086214223dc043162d11660218c308883010c4e743bb807620da1d4c03b008622da178c04315f50b4632f82ae856b33341e241c58eb21d6c67f81c527a21372159c3dd1cc909fe83d8521286909968898ae5222908268898fc6826b136c538412995ae2b3c36181288163207c058939515fe29a2058c81f18b24e5457f8a6680930e6402480d303d6176c2d08045016219cc00a897922de25b41328b6706c60d8409a816709ce270c20090d681630e6402480d30b5a07ac2d085db008a02c41ee82b5041211ec34c896d0e862424745906d0656112c2048421104200643ca92af1f15082602485ad0732034c05883dd03d616842ed804504fe15fc60f86b90cbe19e400c841f0412112c55c8ae326fa327416293ac84ff01242d6839901a602c41ee83a703d6168402290791212011c10493e30abe09fc159882123160b445b991c5158d0b4601d895d144e2acc5688ac9218a0bc2159d13b0dd220745928ac884ff0f741cc88230812263c97e83bc8413197c33d8679104600641558b1081a707ac2ed86f3208102c602485ad0b42176c16880b1008a0474104916f01a609fc4b6890924ce0acc9a48e3e856b16b40f585db0b4201141cc88050e0509fe2ed86970d421c0a069c2d10b4201242d680d3041245bc0228399056a09fc32f93e308f6263a15ac0d31006342c2a38c9d1ce605ca104c0490b5a07ac2d085db05a201142bf80d304121ae432f827f10060abc64e427f855e28b455c8a7515ae4df464e85f1066a0ea493c420981620b442d080490b5a07ac2bf80d300f6176c0228399023a182c2958803078e1f14897896d0e86476c15940d395b629cc56a8e7315c501262d082d10162011425f891d0092034c1e3916f07ba142c13f86cf04110a9e3908ad0841300ec68c8803156e25945548ac314e62b54859858d066a39a43fc85a304121b2c05d8e0484ff0f1c68c88030a8e2adc5548ad5159a0cd40a0420990060de47488a2a8283163467540d387320d84069807b008a0e640a0823d093648344ca414181a6168448e8049008a0e641188209054e446c2e3865f0bb604741dd81410e860ad42c093008283139c27081410b0209fa1ddc52d22b10c5e0ef811702950a9e1cc8363041208c401180d300f201242d082d1016201141cc811d062e007c1e182a7056612ac37a42a78bb6047415984ab0b9e04d46178743054e1ddc92843178bb6047408b8e6509ca173a069c0490bb60e6418b845901a6077c3408de102820d8a069c4590092176c1cc80d3029603ec1b0807d059a0b1c116844b091a07340ba84d70d01034e22c844100920c5c48e85a10ca6176c0228399022e1a046f0854d026a13841b485cb00fa0eec0d1900b0922034a2e5c39906d2012403b82cd058e4fe422584d78786482222cc44100920c5c2d085db07321bd42e7811706c60d8499680fb026a0b1c16a8239059a4fe4273844b078610048fe4441862e24742ed82d1016201141cc84ab096e12e422081e500fa0d8c4c083608883) (q (ReplayFast.packedGroup 6 0xac40eb82a51012082c5468ab1140625340e5856d0f2e42c43e082df06122abc6088cd5046a1d1a105cce10d01075e4ae8a95157e282c56894311566082c70890b1183647743d18b1681c32e2c2b287af002a07541f181d70196478489f8f6b0eba05e46e78f2701c22a5455f8ad128622b247088bc522662d2c2398477042e087c2de845909ae035c2e588ef066627a2065c63d019644fa0ebca3b14823b6462c8a3917521d7417b41d5802a15945c581d503ae28ec76c8c591471075e5c585650cc200540ea855103ae257454a8abf14162b44a188a6f15662e24655839123ba38441978743056244d4689860f1591075e5c58565002a07542a881d708da183a0ebc5651c1a1ebc00a8b8b0cc207542a881d708de3ba402c874101c21d7421d881908db182c236455195822b645698cdd1569075600a86610f5e15945c5863d03aa3dac89f881902f21d742a88ac115b22a5c92c8ad28aa3215c2a882f71481215e5318a6f14d2215c53645519e4e0cbc2a88a95157e282c5688ac91a5a32ac1c8915d226644d42a3848108b115462a88391140a27fc50488578f2e00f22a8cfa90bd63c9c2a88e7d151e2aec55e87bb0f7a47942b489b88aa33ea4696900d0a8e227c2a887bd0f861e5c2b68a928aa324441d541d7955a2a345588a3914ce15b43cb85eb103e2dcc33486670822151c97887c1113e0eaa0eace0d101a00245bc8b8b10ad072e1f191e11752182c5568a8d140615b47f140e19716159470680150f5e0bdc3a0866100b2075c1c881cb087607540bc80e110822c0c89f860b1a260c842a882a51822083c1aa87f7065a38a452945518c164ddc9c641d58d0207541d38fa90aa110ee1fa843f0876438a340ca8f19ba2a4a2a8c5511cfa1e5c2fcc663253515467938c590f76207c4108abb157a15a442891e508f50bde51d8a351db200f20ebc5e705ee320c50441d58bce3c9c8aa81cb04c607543cb8b7119061eec3368f2b1e8215a42a391e508b107568aa8abd152615b401e866317121f0c3cf8bd71c2226e40ea89e50576408c4ed41cb87223c9c0e58abd15262b1c512856d043a01343e18e6d0bf1072e2f38c831e56325449b40158cc201642b28b8b15ba291c5088015157215440e5875d0ef604a20e5cae115ae2a6c5c58add0aca2b142b689690f5e47843058d130c9e31ec0e9869505620a9433281d703961d1c5168cd51c762b3c094848105be11ec33841cb85622b8456b8add12d2314410782351cda2b3c09486c31dee1d844de40159c1a15945c5801519aa04a43ae8ba903960fd421f843b21c649da330cb8b0295183e5c5877b19aa3dac3a383c716f2127c724820f1e5208ac27e85bd01ae03cc81483588aa315945c58ae1158a2ae453a93c7148e2b5c734814b14220e44420846d0c16183c2a88f6b078e21645bc455195ae25a45708acf02521b0c89a875d0ff2135c40c85950ca60f1c10b835088db19842a887af0d0211b23d7cb8b0e1e335495d46819716052c814466195c22a6c915873108db34042b28b8b0d022ae453a8a4714be052c508846d01b2042c0ac8595019911b65628a9b0ada1a540eb8ab918f6198456b8e690cca297c523896908da0bc408f812306ea0d541a984cf099a102c10782bf08e620ec72484811e551a062b28b8b055e02c473e85af8f2e2dfa2a8c56515822a5c6708ab488db2b144b48a9b1572297c56b8c7b1cd21994178837884172afc5598c5915b9052e70685650baa308c0a5846d1a26193c31e880d0aa2082c93b8ded0c163ba45318a6926ee31ea2a8c2a51afe472ca1385030f5d052e70685d5184615942a891e107c6344c327863d198e0a942d780f300ea0ef421a842f029516be2ea848f096e12ec49787db186e4dd427145518baa16bc2b28cdf14de299c53a846f94d2198c6418a6c88db38346118565103216e48f083c701ae082c77492a284170e74706846d103216d42dc843f16f2124c24f851f01e61d64794820b0e820a22236c39d19be159470686511a26193c663880d064211b42d980f3097611bc00c868121220bfc57885510266173a237c11719e2073423785ce897712ec69d446d86420e74497831702ee27ac24b846d0eb23ca43a082fb051116be1d38cdf0aca342c1ce805519de2c0c2d78d209acf03cc03a814c9a4344fc4058b788b5f193c66387db0b5e24bc0a6848f00e916be07984b70b5d342e2b28ee899df03f465c4cdf8c7a4f64963913f09fe2de266ac5650ef63abc377849f092e2de497394271ed60b1c6894cc99b7a0062663c64f1a2618f41519434997f0e3c7eb4cbb8e7e16042754cb9873a44aa653c26105f61eb43a94ca18376070c0a74c9d8f2e4f4a644d1fb0afa160ca148018990f01ec19282a5286a488a63ac79d0b8d31be42585ac88df11bc25d92ea98c716b4448825298b71ac4359816698ab0e1c5934c5396f24c8a628cb7923c5312e46585ac9887028404f84bd00460982620c06d118930ee0e68e1697f32fe42784c379fbe1a023a4c73d0e9130c639e8d5b0e9301845bd8748985f02642dc4c239012486c5814c1190320b64689469fa50a1a7a605cac10cbe198c62d8ab497f323442e34be981fe0e6c11b836497cb02741cb849f190d2f660808d8300f92f4e79086f697831ce47824bb3893a237c0f74b9781fa068a5c7c5d11585) (ReplayFast.packedGroup 6 0x1fb4546875d06b6010c55848a78f2a229a678cd211ae633c45578d2f14f533c655a8d3b1a4223546b98ab514a2360c53d8a8d03d60f74395877115661d7c6788ea69ae735cc55a48d5956a23546b9ca1f0712294246acd210ff635cc54e8d1911aa2abc11b8a7b10061ffc1e3875d237a16bc37b48d59a422ad446a872b151a29446c1cab5071629ec0228a0291ab29ec6b98a9d156a1fec68c8d2106fe200c1e388d509062a340228d3a91ab168c2d580d71f7a23526b9cd21156a29441c58a0301fe360c6b988029b07182c8d14d73878e489a600c20f180216f26b6cbe5155d34ee501838b14a134ae36182e513b1348651c8ab51a170e145284d05800a299a66ac32727712dde19f823b14f60c9c41691cd1aa62d8400c49c5956a1c644a687970ffe1eec2898b548c6306244d442998d8614dc557426795620cb46d88ab515720cb47fe93ed14f643542cc894d138a093c13385c70c622c8429a426794f627145bb894d156a2ae414c8a1f065a3ff49f690d50f420b946558125173e1fcc66a8aad0812099c50193e7156640ac67ec9b90f812dde1278243129a2ad455c8299143e4fb41968a7b21aa166438c871f0dfa1bec5598a8d10421fe402e8373124e2014a068a03025632ac5bb49c5929a2ad455c8299143e0cb47fe93ed21aa30e44e287a111d632ac8e087190e3e2ab45578ab3151a20b419387731f2127162cc85470b8e139422c863110e61ffc590851919f2043a14cc32d1ffa4fb486a80050b321c8410c824b11d6171c44b863105322c8485e85348dab11f436a803b0ff107de55a87250ebe166c4a68cfd14720f541a7821d065a16944e281f716a133f653d82bf156a1c946788a8d0ebe166c4a6833f0092280c96b80a908b226a419a87f90daa4f744c64cf18ebe2ad4392859b041e253486988010906256c61683c7057e26bc06b834f0d8e1b1451c89c1116e0da406d8a7b0732280a66fc4e115f622bc3ff83d899ab0dcc1008823173e1f341364267865a03948c185a5025a099c0fb4147873a03bc0a34c858b6a16e424c919300f93146943859f13b5221620c89db11723c3444292b893134a1c4c44c41a5e211ea04ac61b0129302616283c097d7127c8a68d4a960f11dc36e497598f62932350cc710d1a1ffc40186a10a2a25b2000c00d00021a0242cc51915f518c6318861b0c2e252423d4631929a2a74314847a83f72a743158629129a1fe4583880083ef18ac31485a706aa0d4c7f481fb07a607d631884d680df2a7407285a500de460ca08406f956a2a7407285a5129a169c03787a9065a5042037c0e50b4a18ac31483911eaa135c460888b08f621fc22c806f06a6395c0fc85ca80df03941c885a50c5618a403785a706861fe47f481fb0912088c6048fa3211d05ce4a68a9d156a03946208aaf07221fdc2c785911b460d540fa8ab302e611fc0fb80310e76287a0fbc20f08e633f20faca9d01ca2ad41c887f706aa4ec41e98da30b22163c3f9894d0e6240ac0b9847b09ae194c0fa8ab10e121c1c26181f713c105ce55a8391153a03943fd894d0b4e16ac3fb858f0b224ec43058d190c5218ac1aa83c70ffa0f4c84d803109ae287c32981f510b225d43988a9d0c5218ac4a6847b11421fec55c83ab0f7a1e5c0b9485981ca2ad41c88355041e25346208aaf097e047402c882d064e1cec5288bbb05160dd45f584090afa114442c81e3161131062418c410b4d06fe2be8583105a3b0c8b78b81037e07a404b92e4988333cc3158ae497d70c9c072800514ce2ad44168c4117d62abc241895b0b4e1ff49d84beb864e20b439d87f1179207a42528d53063a2fac00c4c4181ca33cc557873b190900a6014802d04e930de3b390a7100130462a38459214e0e244ed4ba987263a3a101c20312de28e25ccca0314ce0e2c20783351f9e009a5bfc32d1cf12c6e04888a496231ce424e85dd0b0a27a4275823500ad27a62ee91131df5279607d8b42937b45247b592f91d5d252e1ce8d2a926f42b46884929864e4d72488cb31048a04e23c3c9db0432092c3c34859905a1cec193928b2105215e11a8f0486ef02ec1bb47af85564862180c0190afa19e499542fd804201d212fd16b077e0f0c15282fc84bb097412f8301060637722d4c02f005616a23c3c9a504e51a0662084888cc3198c41182ef195617c40d889da8b5f11cc4a5417d817a05f40ad456581ca27b22a8c9290a4a3aa2251c16b077d11be5548d191a0911b64c686e08877121c37042f78ade01b447042df9732113a163c7872009082e2e5888681c3037c0738b1a806b383400a803510121dec581878102024b7c2de84a30046027481d4035802a032c1f987af0aca2e2c5d48819198e344ca0c80e1058e0a7c13081d700b200d410582af03aa02c2105cac515362b745088acf025228b40e5856d0db638ea0ebc3992595075673e85af2861072e5708a9b15ae28445168a5f049633b2070c0150aca0fcc40c864f013a50645d480cb0ea61e540588ae115ae2b3c51692b114bd032e1f985651c1a2e2c06580e123c2344c1529167277610bc0538bfe81c338343bd8b030f02375c080809d085e255c837907e802b15945c5801503aa0f8c065855103aa0f8c00a85651716038468982a5039639f4588882083972e2c2b287af1c1a198400a81d507c6032c070860b1a26))))) (q (q (q (ReplayFast.packedGroup 6 0x175c55c836f0d6d192e0af8a3905ba2a34a028a1f0b0a20b4325881b264a0f1c1f18a03277e299c6c08a9c8c970b745469405143e16144168d11064a1fc43878739155e2ac436182030f2a31f452842dd85ba192a351c82d1aea314a325cab5155e080c3ca86831572207c558882103721cac3618ea105ca09b227cc327113110f671f8fcf02160bc21bdc32d1ff90b76367882d0f62080c3ca815f147225344c384dd156e2ae40f1881f0cbe001453384210faa1af43058803078e0f541e98cdf08a2352c28587d1064a2ddc378420382be28e440b820315660dec55b843d09f21dcc00282dd14cd13e60af8a3906f62adc40b8aaf000a299c21e84f905bb0ef46a582dd0ea113e60af8a39102e080c559837b156e192c27c8a8d087a3d944168683129a1d7467f88010ffe07a42288327143e08742338ea716a913e6325843d04062acc1bd8ab7008620b440b815f147216149e28a1f043a001453386a309f21144184826f1562092c52846b185961d4227cc2031566161441681e903c633fc00c8f7f00fa13e46e046a3905a0c7c8e68dab23f5192e1018ab3156a1cac3968a8d278a287a21ec37b156e080c559815f147210f42c1914d1a0910f61e3843d0eba0dec78d443d878e080c559837b156e20b43f6843d063e200c30586ed0d790dee1bd8987155d0dee40b82031566192c41686b106f6218435187df08a10dee3588203156620b41bd46b184062acc4168ab502be28e41e383e316f2299c2c1878b0fda0c9c7258a1e8c9720b43588b790c96160c3c586bd087a1fb2358c82d0d6221845dc87df1b3521862c1882d1d8e314c3f2930a8d6320b449b881b094a2ee2101c20317310cee1bf839d162a2942101c15f1472253455c820314ce1ac47aa833a8d63010c0bc83d51006200486a818b0eba1d7c54e8359155e083c37b904d20c10cee19d881702be28e44a6820314ce3774358875d0ea21d4c15587bf10c2200c1e382dd877e0b2e15582a50596006427c850305b921864a6876508b223cc459847b0d06182c3fe870310c2023c33782ee90c3057c51c85c70a662e7c00c8419183e328c2ec8a028f7f2ad49f68a508d631a0c40087ff10c21ab655a894d103e2084358847b0d5a236c0478f770f7d1ac631489c515611ab60dc845908f6151c450885122da457c1d5433b82be28e45898ab716561ac4356833a9a17417c2e34b9382e601ba19dcab51572010c2af8ab11dfe1e5c38c8aaf0f761d743a885490a3a1424779833a96572ac455c8ab516262adc0af894d0406299c2af88170f2e1c643dd87c10eba0c243a887530a3a0a948a68d9b00f906064158b79172611340f48180902f2ad40af8a391a16205a453c933004d205e55c840902be28e4341882114a20cb44998d4f004d1fbe0f48b028d67107c72d455d88122dcc558437b926e205a19dca9d04cf099c528415f957229446ca8ab3105a057c3ca882115fe102453383dd0a2e0dec19d4517864e0e5c226437b956a287c3908ab08677057c3ca8aff14ce0f746ca8ab31042102441688a7143e137419d81e314060e64227433b9b2a2acc0af87951042105440f865f06f620b4341833b151a161426e81e310b50cee0268f8904d90af615e89a482bf0dec6ca8ab3105a2e640218ab5067e1a0c4a687ef0aba2cac19d8a03162a0e9c0af855f0b0a2a3402c81bf143e013471d84cd0956145c3ae8c89239a074435986a3268e04ba28bc7ff1002145c0c689a9057e34da0afcb9900861fbc6ca8ab30d062cac19d8b15074e280c8fd875d0ffe20040af8773155d057e0c6833f129a359410782bf13520f5c6a088ab0fe61fd436386c510ea172c0af810b244a03326b2cb4b156134de15d89ba96570f1c8b788010b061d748fd455d9a6e365455983270aba016c18f83251732010c41686830afa160c00c916f00fa078c7ee8b1502c22caa69bcd9515660c7c376855d151a0c9c50f8309156a1fbc9958a031752092c5584c918ed211ea2aecd9515660c7c192882d0b0a1bb42eb86bf03d2078c03e801909f212e42ae47ef9b2a2acc4168ab50e1e1fbc1938a1f0e6e1cb45468aaf0b0a3eea3f7c70f1b2a2acc4168ab50fde324469b916f151a0cec39b8059037e287a1bdcb991b2a2acc20b8823036e20843ca81a5008638fc1bd8a670486373c00c841f055635926e7cb991b2a2acc20b8823014606dc0218e3f14ce0f741bd88210f2a20b4558824b143e0c9c3b88c891b5707a467f4d959b2a2ac26ccd0c704d936565288ab515722e645b987190f2e207c0dc8eff155e1a0c82f8e7314ce34bc50f8d8d849635b6475826c9a774db40ed4b9996262ada592c921143d2c565338ab517320cd47fe48d5a86e4dba1a3c64500f62c548ac85b480871fec55a837f1a4223540218a9d14f60d1c50f83931406177c59243479a4235b446a8043153a29ec04e8d3b0c8a2e341bf8229068d34ee46a8043153a2ad42ef8d3a9adb36345598d2100862a7453d875f1ad9363669088d500862a7453d8ab511fa34ea5c6cb8d185d33c61af85b891fb07ac2ef805f22de43ea021c8d51a422ad4528838b071229ec5018a1f009207ac5468cf115661dc447e916f155e160c3958043157133c65588cf114a2299c6c1ce73157135ce7d48547137d010e50f832711aa20b46788a671a420cfc4a688a7278a) (ReplayFast.packedGroup 6 0x43c41c788028a1b1054286438f858622ac46c890307ae01a40c48185071e1db20ebcab114a201bc5568a670aaa2acc55c8d311956075a2aaca5114ce360c55841f7808601bc556875f173607dc0b844a5841e2e6c557446587ba0d9c1b1839704790ed61ee86b31a96405458082ab059638240b08dc083af2ac40588ab7156a29440378aad129a3dbc72084f703ad0e3e2d58483071902c65288ab903aa2acc1f98ab5129a2ac413f87970162287c1c4824b23822abc9d78f6b18fa358c38584150c1650643f984650e022a7464185a5108a02ec34b40b183aa2acc55c8ab10f2e01bc1c78aaf1a5e02c21c7c38f01ae0e5c0ea8ab315722ac43cb827f14a201bc55683f3156a253436180b101962e1c54e820f17621b7c613875d151a2f2c024860b140625f485882e5124d0e3e1cb8bfe84ff2ac455a827f0e322aca13fcab515621c4c39081d7964a2aba0eac3f317ed046e13f8409156201bc5568ab5129a2ae40ea82ad02362adc5b98ab31042475c5cf87950cd2370c3a981790eba1dcc4008aaf0e26276415f8b4a82370754528811b03ae2aba08dcab103aa2c7455c827f081201bc2528ab3104620d44c1865f084200d4065814b0956174c08d85ce83af075c13f877b071e331c40c8a39076a241a0eacab104fe102455c8a670aaa2abc2ae8ab700de208c41084a503a9157655a806f155a253441186690cce3dbc27b427f956201bc5568ab5129a09fc557855d156e2ae4655859d147217a45338d1f1a5a3dbc4ec45e9855a405453d459d956a01bc5568cab129a3d940028da914ce276433491d68abb2ae45588a51094a2acc7398a671bba352c65e8e9507da007a1c7c77b0b3909fe0118ab50aaa299c6ee82ad1a9632f41e38193003e3f140fd8e9504fe01ec1c78dc91472083c8118a508aab2ae42aa8ab701ee15742ceccc704624dac24f8e488abb2ae42aa8ab701ee331c1d3806f156a28e4774914f0c1e29ea2aacab5156201bc556894d000a28e46968cab22ba151c41f8ab30ee62f8450f8e4114a113de68f89d8894b2e2c53d41d7956a0e2c1c4838514f6280c50f8a3907e608a40eb406f80de29ea1c7d077093e1bdc1af85bc86df1744885433b8a2a3e1a16ec5e91909099e39e8856842717a4617420389ce3cc20afc10512ad04fe48f80f280df2ae4101912500de2ae204fc765218d01be16e833b156e2acc1b787670eca01bc55882dd15662ad4101879502be28e44a6871916e6207c40181b907aa11ec22c88a114a2105442885470f8223ac12583aa813701ec03c85df221501be04d833b156e0dbc04f806f02be0b74559875f155e0e3c3b287670d062534305813f0b32177c3818ef302f207ec03d910a83f74d94a13413f86762adc09f836e82e7099c51c413f85ba2acc3b28767129a2a7431584590ffa057c51c8043027e0d4c2ce8a9d02be28e4021835301be0d444a687f903f6084c2e586c9156104fe0af8a39065a2942037cab502be28e416e8ab300861d7c557838f0aba1d943b38683129a280c09f84a5078e45344018173153a40443fb806e82e7166424f87030dee083c7e8413f8406057c51c860b0d5222f40b99113054a35fc1e08555205a502a04fc15f1472080c16e8ab306762adc1b7875f155e0e3c2ae87650ece026c09f860b09ee22f40b991130c9219141528d7f0782509c2aa902d02ea315c744809f03c646046a941739406253454e940d0b4a163c0b985ab21aa1a0227bc13f0c16057c10182dd15660cec55b836f0ebe2abc1c7855d013607ac6358451089e0be41ce9013230235fc2aa902d1d1104fe10182dd15660cec55b836f0aba026c09f84a503d61aec35e8451089e178c2a7839d0b1201ec80944a5956a057c51c82dd15661d7c557838f0aba1d943b3894d1406129454e940d00de2e4c86a858f276201b43fe88c5091216aa252c15f1a96192c2528497284e0a9427b464b893e129694e85bc827f057c101879505ba0cec55b8ab3071e026c51c914d07c2208420484a50c962a34326855f0a9e147429287c10eb20bfc18483b90032078c35d8453039e04fc7c08a030b7a2e4a326c33b156e057c16e8ab306de1d7c557838f229a192c5468a39078e200c3b287670086026c341894d0d7a07ac5018b930b32127c38186f7041e355a325c57f2551129616e8ab3156a1c64558438f9a0a28e219dc09b156a057c51c882b067607ac501838f10360f1c1f18a67065e40447068a9c871f20ac04d8d1107ea204a19dc82b01360b740af833b235a3f2219dc82b04061e5419d8d1107ea0c846668450867720ac04d82dd15662ad410187950d06206c62986bd07c6157c2bf8a8d0e620cec3e088210612395204dc75d06de2adc3f7875d06de2adc41582dd15662ad41018795269a1af42af87bb130e026a1b7c2dd1566080c3ca815f14721a0c3ff8f5510020f5435642dd84060b743e4838f156e0dbc305864b094a33fa325c65f15723234101438f8f921f2c416878b17722de432681e908a21af418281cd0ab600621b7cca505bb0dbc305864b156e0b7454694050b0a20b40af8a39000a299c3ef838f22260c941ef87f10e72321a3efc2dd151a080c3ca93390cbe207c55c438f953a2ad450f838f0b0a280c02b940d185216ac3fb84731902175c275821d0e722aba1b7c2dd151a161441682030f2a)) (q (ReplayFast.packedGroup 6 0x4bbc52149a3a6422b024c2d331158126066dc8a9692ff268c553497da43e29c24abd22b15c125368cc8ac0926f3734570491f92fe2582483caef1485240e2488e2c91e731ec5eb86270c4a3d54177825b0de9180630080148c0b181400a479b8ada076443f88811096013c2b084cf0de64bcc3cd8c4091bf001453045878b0e0052304c60900292266632849d0bc235145e448638e321c1a430ccaf15b5217e52e92d10ffd215e08087c88d5b01d435648418716282241fca6d1a1a29aa40bc5b508e644ca3f8d279149103262f785f5036603223f7ca450c2228ea3efc4f10be91f2e1278d631a1a150c3d347c98b7216f42e990328f7f056c2f942118422468a3c3d16515091d2609a8ceb15951ba63088a7c8d631ac43a946ad81de0352354c7a709ce245234cc4f500311a4e2d185a501c62722108ce250a56084487e90e120ee4482343c5e122090b7e16f845284fb199c4e6416784fa059a340c6b31f1918be3178a788ce32c744068d13054a0f022a7c55b0a9e1ae22fdc52f0bf519363a88af309fa351403e464b9b6601f2317c60d14f9183e68982dc827f04fc2dc45e9a0da47d22cec21d1fc232fc1a8818913a9157623d90a08aab42ac26b45038ee61d4c63284cb8ea23ae48d84445888a1cec0494015802a29ea25acc711d0611621bbd0ed0d0d02fe05f8376894b2e7c19a813900161a62208c5e11eb10b86399827485331fcc7f6427989720062108c0ff244d0046008885e83fb206408dc211077902c61998652810319a49ea881e802b0054558406f8dd22be4349404383fa22c200acab5016228e40378aad129a010c55b801507c6046c54e808108121acc55c8a510a660cb41c288e906ea093c1288c6d0cd2249c2d6916910e21f3489a8aaf1ed6182c5908c29021d02060218ab702362a7400a83e3016228e40408a5115722acc3cb881f156a1c6455c879700de2ab46b183bf129a19a4333916704f21c1c63e8251124e287c2e391690e221f3455792f11ed615b40ca8a8d0e7a358213ccab5070a0cb44a686c30d923ff455785c71ed61a5c0fdc60b1641046e0218ab7006a12fc5c58ab315721e5c55a8719016228e40378aad0ba62dcc40f81b90cce294419684150b5a232c057824b143e0a644c28704815f1c1c38586c9096100560218ab7016202bc25f811b002a2a7208dc11b155e02bc241806f155a2ad4361871314ce02c451c894d169a087c10b81d7108e212440287e30b45075e38986c3169a087424181d7009e0e447dc884115c9075e38986c3169a085c10f8c2d0906133c2658515095a266c070862315ca169a0b9c4830d861c4c2b68c272266087410f82170c5e133c21187e3233502be55a806f155a075c54e8a8d02362abc361871314ce010c55b80b114722ae47748e0322ba34b465581730b1e139c55988cd10521dd42588c5d015d05ce641915d1a5a32ac0b9898283af2a3408d8aaf0d862ad438980b11472299c1978043156e01bc5568b8b15722acc2f587970ba6075c64b8b73103e470410b840f0822104c3338c6283af02c4690411b80862adc0588a6700de3ba408d8a8d0e7a09e20b9cc4b2675046e0588ab500de299c77482631572046c0218ab7155a12fc38f90370e7645746968cab156602443cb856d114a12d20b5d2f10621046e0218ab7016200545338043156e02c40378d5b0e923ba2021c0b1147234140378ab5016228e4556894d157236a46558043155e3d944ec8d3114a1010e528806f155a2ae40eb866902d62acc0b98a9d1dce2a3465580b1147236a41d38043156a253428682e1104210242528a1f0e76046c3b98ba5092e127c0fd8165231912962e3871f049608643c3870b08f61314026862505c71bcc34a42e1816228e41968ab500de1e5440e9279143e1dcc193873b04ff1d4475c87ea83af05cc54e806f02d62acc7738a8d15722ab465580b1147236a4021894d05de341c52887bf065a171c6d8847a82e7010c058817282e30f4c3b3817082d72ad40378aad016228e40b58a9d0ff634640eb90d50e3225344f9902b1eaa11ec22c81f704fe20146b18a5084ff1fe42d286cb0d9203820fbc7990ce1075e171880282d705ac3cb8ab882d705ac1318ab5016228e40378719155a075c1348f551b5207da134c56b1ec507de4a689b905c2208455c41d7956a1c640378aad0f7a24ec3ae875f151a237c557416b874e287c5288ab5016228e4021806f0e322ab44a6832d049633a410c837506f22abc0da811b0752358c4e986c91b1e26043ae876509ae194c05c80bb092e2cca058c06f155a2ad44a680b1156e010c5288ab104fe075c0b58ab303ee4b745018269143e092c55c8d3119561e5c64189d30e1609041dac7f50e0209de085897884d307dc0b58ab303ae2ac40588ab717ca129417641f782d62acc0eb83a704fe2ac40588ab714a201bc54e8d1903ee2abc6978a1f04962adc55a806f155a253455c8d311956417c5b98c83100640ac6088241175905ae3d881d707ba0e9c13f8ab101622adc0218a51067e01bc556894d157234c4655850d0a8e171c2d6855502364b7450182770f2a1eac26e8d630d662c046a1816b10c6115c50f86970076092c13442778236075c1da92a504ee33fc3b9810108c909de1ee87510ea6152428182cb013209dc5804555956e01bc5568a9d1a32) (ReplayFast.packedGroup 6 0x9e40ef81e514ae255c3cb84d5112a1c642ed8055097210042718ccb0a9a173c099892f12fe24640d6860b0c0110060c08a5b20524d14575827903be079452b89570f2e1354926814b15d6296c814827903ca0084529895714ae06049a281df0f2e1354200807d056214cc44a86c30e3212fc49c897f094e06b43f184571e021c12200c4b90146225481485db070201542ba8d6f09c625fc200852b1232301c30044d58e3240a42ed838100aa2bac1bf873d155e38b405984ab00320c6c5f1828e84f3060413c924d09aa296c814838100aa2bac1bf85db1b4a054433c82fd9ad20bf233cca5b030240a40a58aea89ab09e452d90290042294c5758381151a06049a28957112a01541bf8a57249a4e9c4c1864309560c0e2ed8151174e00542008ccb09c509e652d902915d60e040c0934512ae01541bf873d2716295c14187190f2e0c243e0855f0bb63694274811704f1081e28287508303296c81480210702060444c8a2f06fe2bac10387850eba217a103c89914720a3439f805d00aa0c9c148820718921fac414858114ba4e9403e8eb703ca112c1f08cb714910606575838114b640a41bf873f00ba01541938291040e28bc894892303010a3602e873f064e0c0c14141818302017402a83270e7e0a441038eb714ba0ef4115c0051491060602e8055064e1cfc14882071d6e04f20b3ccb11129008652f8a5b045615e429c80210702015457585e3180607ac1bf8181022e295c00c831b02cd06061c08aeb06fe296c29c8021045615fc0c0857900aa178c601919d04b2493426a8074845740a429c80210702015457585e3180607ac1bf895704560a3418d825908a6295c03a882b236a135625b8902851b1bb42f1805503d605449f186bf033e20ac130924d229e35a2115ca570bc601540f5815102ce0c8426a91b50e7a50bc274828d09d601f4115846b01dd13564158d110d81059e14784530e7a20ac8da40218bc60dfc1c0805515d607ac0a88c030392295c26a87b509d2138c01089570e7a19e437691b5012e0c6c41591b702cd1ed61c08aeb06fe15fc2bc80190636255c04b8167851e0a1c39e9433236a20ac0b340218bc601549f184e909c6067c2d9873d0042304a26ac38100aa178c1bf8aeb03d6300c0e48a57096e12e42e480750032025c18d8c3f12ae0a3c11584d5236a20ac35f4539a0520e045758b992672259c61d805c835b1b0c81485db0702015425f8939145e47945908d83035a1a542af85390ad63654073834d13a201b437087b5119a11f42588bb49b2b16ac23984e31cc6255a0d6d02906fe07440d6815101ae16942c789570b3e29444c14d839906297a3c5c829064e41143c58bb916f2252a6c0c16900291c7638e8719145135d6319897a98d3174c29b429b8132412c634829b2215237632988dc9acb18dc3004d57820e180a69bd05d0d55348603d80770ca92f4625e8bd1283616ec11c90f29a3318d431c807c9a0b016414744f9905a13e21c3c04d070e09ca677c16f0cee180a674c57d0cea1af266fc16f077d33462c28cd097771cec416832703c62eec6a94cc1a2de160c9954caf87062832652c65f0c05321e0a98602990b07a435d4b0d98ca1cec1938b0d0ddd31fe71284970baa3894845852b0bce49b40ca82310d5931ae1b18cc106cd051e2488d6103ca051a62ec24f1d61314e8a288130c824522625cc392306043a622c4970ddd30463218c109883174c24e841d25fe3514a0c830d00f6179a617d41b0131307e33186a09823190403e4c078cfe19f400c49a1902620443208b788db31b646b189a097ef188c9d941c7838e05da5e0c601252a00525d1c5e117452cae47784d696232cac5074a51896227a646488cd0d2e093427347898f1229445e48c648f132c444f4878917812fc62ee853697df185c2c690c097c31bbc37b873d13252ea64c79278973340a49f383809727090c4314b418f7a14543e043ab8cea0c56282860080cf0eac18a406580ce019247fc71711fd000e198800281931fdc0644af58fea3fa2358c58d273d196e7a186b08cb301dc93245e78bce196232ac5e70cb5181e2f38654803f179c00f41758bce05d2284c5e70a1105de2f38176802b181c00a46038c060052083c107002926c65a080148a03140400a463b8c76005231fc63f0029190e32180148bfb17f400a45ff8bfe00520b1c163002905a60b4801482df05bc00a463d8c7a0052320c641002919fe33f80148cef19dc00a46758cea0052339c673002918e631c80148c6f18dc00a46358c6a0052319c6330029141628280148cfb19f400a45078a0e005227fc4ff0029257e0158af49187149c4af406580ca230a014c029136124ae38b8c7e91ff003c4954003800623fa1bdc38506f5154683a8550970f185c9d449ad8eaa26b25bbd2c315b120fe41f8a7088df179c2374b33874e0aba595d12d15bd2c965f78a42962b4afc56f4aef926e31120abc5dd02ad2ae639d9328956f1cdc5d44ab58726301a559c7131695038601580e095631cdc71d41139cca044a018c02d00612abe39e9070955b1c747da49c9805e27224e0c02d13812a7603d92b4951b17846774a7b8ba64432533d06327bd29462f08bf094731cf48bd4a1f872e467a18cc41f06310b2e15682ca9407193c405489b8582226a4f9c77f26cd273625f931a938b))) (q (q (ReplayFast.packedGroup 6 0xeaa2b1c0550e7a15e42f1884d1bc2357226ac731100240ac3de905f057626e2115cfc50eba01dc5758ac1130e2b7c0108a43070628342ec834b13ce081e84f897e819b0fdc4a5409b8812103c225914d14e1008652f822b0d06008426a8381019a026c52c873b15d60c9c103879504fd0d0675c8750840f296c11583410702033404d8a5915d640a41bf8207199a158a103c82114b640a457581df00422604115834114ba28bc1c8820700320b6c0028da9110a19a440f420789aa08ac04d8a5918b21eac1034563864e112c1e3868314ba28bc00288031492182c968914d093e398226ac09b14b21dcc066422b94b60d0452e8381019a026c52c8aeb064e28bc814837f14a64ee427c914d04550d061c080cd0136296439d8aeb064e008452d8a2f20520dfc73387850f162d841a08a53121a07ac1dc93b886831a0c60e409b94be026c9398820835701f40c3c1690c05026e0668aeb0136261c010898114b61cc4517839112720e041318a530ada0d0463d8bd7030e06ac3cd8a5686831354529409b8042260452d8731145e0e441c0826314ba026c529856d0682135615b8a5e868324e44798a5e8137296c52e8409019a28bc8148aeb07020dfc0f5809b000a29241a08af108960c6c4ab881f05de1e543ce89db034a00641a58bef15ce293a1a5cd1907550d2633a86008683296c52e80cd20522bac1e3914d10021d740eb897f128e13fc63b895683af177c09e41818d7216242a4854f0ead04f61ef83e12215026e52f8a5d145e3d5400281b90702098c04d8f7700ce1064459889e8137207452e8a2f000a29240dc865f14b640a457581eb081200844c08731019a0dfc3e0856313b60bac09e844b078e4534401809b0c1625fc4a384a6827b157c52d902915d607ac01089810e6203341c0832114ae218c38587f30bb21ae4573860b098225fa066c0211302296c517902915d60dfc44a872b03ae04f49a2895709aa07ac2ba8409089e112c415830914ba1d7c7b280cd103a1ef2066ca5d0ebe296c39589390f8615a40c082ef06960d241a083d511da1b7c22c81b1036a1fcc066898c8aeb296c8148aeb09aa07ac09e934512ae075c0108981112a1cac1c0857510564d7418483211a22206c3ae87c30abe267a2bac13d2499135652d813d268a255c0eb8021130222543958a2f072224e41c0826315d60dfc529833d09aa2974411875f0eaa3d946d4866913be116219ec4090679135652d8021130204f49a28a2f14a615b44ab88950e560e44814838104c62bac5e188230cd2052c4bf8483099e2084027879f18dd0cf62b6872b056e31ec5eb81d1030e06ac22583090f861f043b187610f3e01ba15bc6690cce20743e092f11eee2c6c033413d94be296c814837f03ae2bac1c083272772294c5178391027a0cf452e8005149215342ba84d525a20adc0b48b968aeb2bac52d8a2f072240a41bf81d707020c9c9dc8a53027a0cf452e854d03ca0ada2a6c6630c22262215bc89514b600844c0902906fe075c5758381064e4ee45298a2f027a0cf452e83911b521d5449c8f6508f621fc95c8f0d0a9a0adc636454d94b640a41bf81d715d60e041938a2f027a0cf452e800514920ef415282ab00fa149e60384a789fe180215bc93914b619a415b413d912a296c010898120520dfc0eb8aeb07020c9c9dc8a53145e24e430584d503a23c3434786950cd2157c293813d094e2972293caeb14b640a40f2860b07020c9c20484350a4e2ee4673921c8a4f2974659882089ab225452d902906fe075c5758381064e4ee45298a2f1272112c22a8409105229745cf9287094f3d946d482b793b2295a0ebca5b112a28bc8148aeb078e0adc2538a5903ae294c48681eb12ae0ee452e803703d631b432f90ae877320b45bc83f707c62ee49e685832412463c97086a283af2bac1dc83e31492297c52d80211302295c49c8a2f15d632ac696915d0a8e211c0eb84d4894f0adc01087b10e810ade1e38a5b112a0adc9a2818114ae00844c08939145e296c5758b79094e4f343278a5302e625fa253ca570042260452d8939145e2bac2538a5302e6135601a8a4e894f2bac4158a5b20522bac0f585d90d76255c32f8c82856f2254010898114b61cac8148aeb07020dfc19382b70f162de41fa855f0a4a149c871804b1cc2129a15bc38115d60c9c52d8a2f205229741dc8a53121a07ac41682b70d6608aa1dcca5d078e28bc575800510062004524860b0c221d748a684ff002a05bc1dc84dd0ead129e4bf84018906133a13ccb1315d5060669e8a5c8043008452b411587ee3582010c11514b606049a290290042294c4ab8aeb0f2e09e444a8c5920520e0402a8aeb06fe176c1a684d5033a32e21a6c11703be30cc650867f039d09e652984bf14b624e436786c3249a2de41f18d01035a280c52741ad8f2e1c6438287f91906163c2c885410cd2294208aca5b03024d14814802112ae0e0402a8aeb04f2077c0f285db14ae1c643cb84d5112a49343618401035a11cc38284ab022a138a0d6c18114b640a49a28aeb04f2077c0f28a5712ae1e5c26a924d035a052c52741ad94b640a452b802114a606049a28aeb04f2077c0f289570f2e135444a86c30e3224e451781ad0dc244cc311834d042e275422bc8050b4d045608a858a8803060452d902907020084529934515d6) (ReplayFast.packedGroup 6 0xe141488a4515d6291c04d8aff14620f8c17e8a3b001200f462c83ad045601f45758021070a0e045238aff14620f8c1bf828485d300841c282fd1476291c62c82e887074d140108385007a0e045758731138a260451c8d6085d32bac01e800900420e1404d8291148a0bf45238aff14620794174838300fa0eb632091e0870700241c0885515d60dfc1c0803d001200841c28a3b07c6204c22481d1268a0e0c4c0856d0d2a182c8f0438380aa0a3c51f8d3317250bf65758021070a0a445898a4485d300841c28291148a026c57582e9162628ea174c021268a0e041c28a4720be1c3c131900d1a6216b404888cb114a28fc76c882102d60dac057416b8ada05ac49d429192fe200c30b860b007a2bac0108385052228ec0f585d90ce61ae42af82e90e1e25fc401862b0c520e040108385148e026c9a2893504c6200482f876713723b643e042e992fe200c30b860b007a2bac0108385052228ec0f583810ff6026c1bf85d90ce60ba435c860109fe38da174c1eb0bc6213469382fd0636158c73742919c3225fa04dc97f070200841c28009007a2bac1bf832701364ee451d82071c322912103c327277228ec52388291a6a26847f28a30813700841c28a4715d6026c51d8207148a2de41f18a31081e208c32f86630c82321c68b420792fe00841c2809b1c3228ea0d9c81f18c21a3204dc97f00420e1449a8a47007a2bac5cc882d03d610241dc8a451002251c401860b0a3618ac67486b31a0228c44118d17075a3d744108b9f03660ba458b4009807a00841c08aeb06fe1d740048327019a026c1c28a45040e28ec69f93b8840f026c1c08021070a2bac01e8009019a2914103889506fe0c9c14889810e561d7413187ff10021d54878860b0c4e25fc16a847319fe03f42de42d58dba1b9436382bf1381026e16a8ac115d60e0401e8009019a2b7c3ae809b21e225fa04dcaeb070200f400482d512ae0e0c560837f040e0c9c14880210eee33fc0f280fd0136208c32f86630c7e180474685be8803105420b86f487070b545608aeb070200f400480cd15be1d7487885d5154d0b5601e800919fe00f41bf8aeb070200245218327019a4ee456f83e10ead03361938bb910520332148c0550e7e438c16a8290807b00848148caf148500261038009257600f444a875d15d60e0c3f9840102964cd436e4401840e00f49094383840e00f49098aeb007a081c00492bb152e290c44a875d029625fc99a93731d4d09e63cf8310801300f41038aeb00122c4c909400995d60e040108207112a00f49098a4306fe2c0c0048a8d12fe0e0c321827887070cb4181c58d19d62b4a13cca8d03ca015407785db0cf20c0c7cc85c90c0508ae32180ee807b081c01083851cde00f41c08021070a081c44a8aeb160600240f28a8d12fe2c4c51d822b04f2190c0778a3084f3291c0108ed915fd08ae5238919147d03be0b4916b034603bc2838014807b0dfc575838104c600841c28935040e04745238895045628ec9a28981007a1d74004833d0ada2714698882313be052c423897f009e1002115c279007b26040108385126a0e045238207138a4d1444a875d04c6291401e8a3b04560e0c2ef8cb112fe18ac26a438386fe2bac1c08207268a00841c28a47148a098c3ae8895138a24d44c0803d147607ac1158383103e208457f865f081228c435c85290f2645345784383a0c63a2c142c82108122bc2115c981268a0e040108385148e1e7c5228935040e271444a875d04c61ffc400818d04561f0c3ae838100420e145239345148a081c40083c70ffe182c3ca8aeb04c622544e28935007a28ec0f5923f06fe157c1c182b11ebe0afc03e8a311d4e148c296897f0eb62cfc2ef82ab0b7e1ae4079828519910e0e289855f031a182c51d81eb148e24d44d48daf0cbe0e0c35c422b857626e40338c4d0902228436393270dc900f62b6803d0f861e7c65886270c4a26e415d8800840f00841038385148e08ac3b98ed88707162c2ec8a3a845708ac4bf8021040e0e14814875d07022bac3b98fc5268a2a344c0803d0af228ea115c021040e0e1449a8381148e40a4115875d04c62bac1bf85990ee63f143bd934502f2079452284d513021cf418dc5db00aa19e4351815100320bf40ce938a840f1dcc0108a4307062834575820703ca3f12103c77b040e20bc56f89570042290c115838115d60dfc202831b00321e2c533844f0f36103c9038a708f372b04411865f0cc61e6c7e2478b8eba1acc6c2440595821154229906305ae10243598823080a197c33181930c05081e3bd8adf0042290c1c18a0d04561d741c08aeb06fe07ac1038019063600144008a71078e107c22542078ef62b7c3ae8d3f1f8a2bac521822b0ef62b7c3c5875d0042290c1c18a0d15d607ac00287ff14e2182c0b08cdf172e081a3cdc1630c051e2e3598757800a29c2351c1170cf3176c6d2457580aa1cf4854422b8aea1dcc11586830eba2bac1bf8fc50ef62b7c41787ff0c1618442828d81002a482469245758ee608ac3ae802115d60dfc8148385268a3f140f2857513021dec2c5c56d0e621a0c522882f0f860c2475945759f8a00841c2902904561d745758381151a25fc3bd90f1148908ae010822b20520e1451d85751f8a15e603b8d5e8aeb2bac010822b070a28ec4c38a450eba25fc3ff909f0c16)) (q (ReplayFast.packedGroup 6 0x1aca181caeb007a052c4ab897f0bfa225457580f316f200dc1c0803d001214e402a8ad90042290c196837f0606190c03e83210cee2b4c33c8797102610d480c8aff14e11b3698885788bfb2bac0798b79070200f429c837f147201f40f28f6b033e4e22079c5fd15d6255c01b8381007a002429c80f315821b3432f8663094d1b3601b85fd15d600f41c08539001203cc8f08dc48cf30bec61546778bb6015468186788bfb00dc1c080090a720084521832d0c9e1904295897f0b1a2b4c6758d39159503ce41580f3279a4c942bf8b788af30a946bf86b30bfa4c1229cc957040e00dc54b8ad900122bac569853910562b042bc8a710cee4782348c5050d6519de2b687970e360e04131860b18f6172615b88208b17188c30f83d909c222ba2bcc03715a639cc0104539806e2b4c4ab820700422bac29c83e314e239cc56c45398012204c103452d9ac614b436486528a5b358c383870504a2272a294cd6313961c2a188cadf05231d5c5214207806e2b644ab86cd006e2a5c56c85290522081c01b8adf15b2290c1888f5512ae182c01e8aeb03d600dc56f8961001200841c0837f20be207c4108aff0cbe102453885390a5a157c26086b908f6177c315897e8a5b102429c896104c614b467e453983d6142c314914d154e2bc4573452d8c3a1012188c957006e2b7c56c8021148622543af87bb15be1d7c54b89610ad20c4440083d508f6130682f881f10a22082188cf5515bd0a46103803715be2a5c56c831102ce00dc56c852912ae207c01b89570a5a157c0108a4315be32dc538803d15d607ac00483810cbe176435c84d5222625fc56982910b1a1304385452d806e290c56f8cb714e200f4575800907020dfc2024311806e00845218adf12ae00f45758207152e2b64004838106fe0c44294c71b15a50c4665b8a7104c61ffc3af8acb080a417c40f866d0cd60c4226ac32107be3682202c1eb06961acc20283df15e110160f58d1907fe13fc8a680ef00f90ffe17f80190cee18021a5c5050cb20d2a188c7ff0ece02441ff408b914223d4188808b07ef023c337420792ae00dc56c8021148600f4560820707ee19a433384051a1511269a4870a880b00dc5218adf15822b644b084490c4e18942024449806e290c56f8ac115b225843ff87650ece36a423d43f795b22a5c560856d15be25846d486910c4a0fdc202cf5508f50fde56c836b15810ee63cf8c7486d7417c6988c75103d081e5608adf1b522b0456c811d040e19a4333905f0de5081e5608ad9023a075e82f8d31103e1e7437940f390564d7440d83211a2100de0108385148e28fc07993451db200dc44a8291176100de0108385148e03cc76c8037078e00f4575837f03ae081c03e81e506d60ee44108409089e2b9c41743b980420e141b58a4503ae081c03e8179148e03cc9a28ed9120e28fc01b893512fe40ac739896d199e26a21b5c1d7040e01f40108385148e03cc76c8037078e2bac4c38f6b14763164321420780420e1452380f3268a3b644838a3f006e0f1c49a8d631ce614344108a3108120dac20b8d4b10c61c2c47585ad0d9212ac32980b9092a4e3a0ebc38100420e1452380f31db200dc1e3800915d60c8411a82d9054a2bfc51840f380420e1451f8037078e002401e838115d60dfc19380f30e1e1c7c3898981112a01541468a3905064e2c3f581e50b0201f2079c021070a28fc1c08021070a291c01b83c706fe00f45758327277228ec3d88009023a075c44a873b040e29142a68cab1a6214341d6897f188a2e9468480f3093e2ae431f8e0e875b139c48585470c4243c4161838f0eda3dbc1c1c6f321d9075e1c08021070a291c01b83c706fe00f45758327277228ec3d889350012075c4bf8207148a029431090f11d4232ac698876b0a8e1164115c3d1071d075e1c08021070a291c01b83c706fe00f45758327277228ec49a8009023a2e2c522854d014a3a846558d310a8e08ac0eb879521ce0a461b5882084571ffc5598627057e1bd20ebc9350ed611640bc83d11462026e3a892a509fe01f201bc1d7112a00dc04d8021070a24d45238aeb045628fc3d08b8b148a0bf41488a3a85fb20044018d310ed6189c4ec4291813600f42ea8037070208ac57583270f2a0dfc0f593b900be492c3ec807c845700dc01083851db2291a0ebc037070200841c28a4703ae1cec76c41d7806e00841c28a471db200f404d8009188a0e0468480f3006e1e54010838515d60c9c3f48829148a200c3058e0e806f026c0108385001200f41c08aeb03ae1c3c1488037112a27143958539130100de2ef8c451a1208ac0798a45006e16e2148c1d700420e145238291148a200c30587ef103e026c387838100420e1452380090cbe180c0a98d1714620bf481e889485fb31146848d568523075c04d870f15d62e2c148865107050a46387800915d62e2c40c83f70705075e04d803d0522177c57581eb00420e14523800906fe2bfc51882fd148a207c41080370cbe102435c8b990abe4d143e08ec9061222540eb844a85fb20ac8d64291813600841c28a4700122bac51d8aff14620a4452283e310320ba662c863c852300841c28381148e28ec57f8a310012098c3fd88031042207c30587ef0cbe1a1415b860314820a160b784dd0cb508ae41586471021026e01083850136291c76c82e90042) (q (ReplayFast.packedGroup 6 0x44c0688791106a1e1453e8a89014e066462c8b890f2a10246ee81fd2292127c22241a7a79e0d4206cc0d9021604aa058c331016104fe08980d1106a394a07ec725065a39a43fc859514a21e4a068ca8901fa044c0f680d101fa069a068c13f0c7a107424785d30b7203f450181130c06485c068865702c6070c15183710b9e446479084ab0f2a08341218d15107d03f607e8a888237208c20481fc81fb066418d813f140645242e98113014e2e24204811b01fa067218dc11314f907e6006846112110666089819881fb17845d185b9229203f41b841998c7a2c7441a8775103205dc8a4413f9512066409f811303db47446dd4199814e04fc31e8199034f197c6dd413f95122a140898b1d106a1dd40d380a715d607b42ea81f9163a207c3ca8f43104604fc204880d023507e62ea86631e8219ac3368951157628ec4e68a53157a0cb4361850d192e1fe42d6821711dd07b60538113163a20d43ba87b1034e1fec0f68823103e475c204879503fa0f1c8a4880d0a162fd405c81f914f90bd64e68b0683f32bac9188a3314fe29dc4fe872b23ba292c1969023101e087c2398459136a263436e41ed822647440d3c0a7022618f40cc867f180e18f458e82ab106a1db43ba84ff229506660cc86030c0217540d3417789fe0a1400a411382ee044c2ef80a70012191c0f681f91a02191c48d80d701fa44fc1e3835283f32c745d18c23229507b60538a3282ef4efc08985df0c8e029c7078e6101fa44fc58181771a1e0ff416481c7276e1d6498885090b1219cc35c8d870c05071e7468758837719cc0cccea30c0105de323913f2292177c09f82ad068d044e32381130bba05dc41385851f0a1b040cc8ef482ef044c2ee80a70c8e152c0bb8f82833b16e40bbcb5b02ee06741f58c4f0c1d05de89f916b00ee183a089d3bf150a191c089854b0ba216d40bb8f6b0ef63bcc24f819d00fa0b243ac8193a62214220bbc0d700b2029c1d0800902ee0f1c0ce8c4f22521d0417a8a3322ee0d641969297253105de05385b508e601641d0913f103240cc011846b24d21d0417a8a331512394447b865f2592173c93e91168227029c32381771ed61dec0898a891b7626ac32f87950c061d4c0c982c907f905de053864702ee044c5448dbb0cbe180c30081a796b63cd20bbc647102a44fc0bb8a891b76197c301831b0c0105de6c081691d1a465c30141138c8e452428f8b391f7e069c00a40a7814e3f0432791a3022505d60fc89c08227044c05383e90f36029c7e083e92556193c27f86010cbe49fa089c0a707f60fe40ab80a7277e3f043c0864f0f160fec1f4854b1e4207b2053c0a702ea03fc1b385e122c21404323863d1a2619443278835045a16ec089848f00ea03540e381770b9e06eca1646a38e262b3a1b8c8150d4620620bac5011a261e0c8b094190c9e194431e8647106a029c07f81131c4a3a347948df28227459c1528a9d02260dc40ba85090ed9029e280864722c220d4a0c863d014e1e6e9558a7d17122a223c9c2f11a19140640c91610eea20d489f81010a950d2628083488f1f2aec8998abc8f173f041f4878f093e2f4c2de454f971a01f20f6c5d10b6a2e3474687511b8e3a540f6854e814f1dd46639161101a344c11f8c99014e4b8a3b6c4dd22611a8e5dc88348d3b07ac2ef805e8cef1b0c3cc8b688a3f19dc5ad80150c06147c8cb46778b7216f434e851f0c0117f637b820f06b102fe05f80ea85af0fcc87d4191971218f416b819116f2208c32f84a68aa718f440c913f0f0205a46c085530d664e4a0c8c8231712197c0c8431b8c7a44fc7b59026832318f440c86030c0244fc7b5850703221f2216bc63d106a2e14148c811102a0b5c3008603167235520c7c57d1b862cfc156818f07c2154c7db86bc851b42cc561428983d210c48d940b38c6a34648b783250ef20d5c22a407f850e0a2439f8058807b455c04c403789fe1d62010c65b1601002603f838115d602cc1938037001200f41bf811115be008466a828d23f6160c8a68290862f0bc42d68eb110e2043a146c5d927ce335419384dd0f564a0c33d8421062e173c99591c32866310c3e78288804300dc5758381007a0024059807f15a6044456f8957148625840108ac106360a3439d889519561d546d4850d1a62171c7b2847a8aef141c3a84563976a358c25584ad0b9602e42838af308e114e656f89611b4e198c3aa8cab237234c41778b16876f1dac10f86de851b0c9c14687ea863704445608adf0f2a13743d5800503be045c53886b30636073c0b7866316f90c6e32f8b7c851b044456f832714863ae414680790aee1d5c19386b31b8213743e983b6851b3ae481887d30ea101fe1c08aeb0166002401e828d00fe01720b3c73f1472226403e81e5063503ce0ef86a2816700dc570803701e62b7c01e83810a7201540048aeb06fe17f432f80b30c16059c39e8bbf12fe188430b8ac1080a07ac2f18d271f32180a0b3c03701e6484a059c03701e62b7c56c81670bfa03cc29c8037001200f41c08aeb0e7a2efc51c8adf15b20154521837f15a61e5c65b8a71104210242b18ac1105e198c2ed867703ca2abc03e80b30e0f13fc9754677889e0f8433b45638e7a2efc51c805503d6178ca17807d0ac60c6a2fec03715b20c0e6418ad281e7002457580f316f20c0c40c4435a622) (ReplayFast.packedGroup 6 0x1db405c87411a020fec004845b0cd21e040568a5914aa293c5178a571f52147a056caff16621e5412180ad05151e0600492bb14d629bc5188cdb149229945318a6d261e417c4e5445b957e294c22d8a688edb141c99940b7816e182236acb33271905ce00983fd030e154c35483fb0bca1b3432f8c3d166647245358a6f146229940b98a628d9b1804301830b25111aa633f80130c861904581807d054a1b3233fc01307c6206489f8d810a0a1d3435990188aa7154c33bca9f037a36b45c445538cee154c5058a05270e27fa33bca3b14824e1c51a45538b1a38c457e8fb888bf198c5298a691cfa2bfa0c3c1870c7a046c323819d0ba616e41578b5b1949061e3238187033b004c501809c830f004c70683fd023618dc1fd8647097e174c5018b79030e344c32888090642117c11380b9055e455433693770cc63ea455d8a5314762af42e387dd01f9061e0098a0316f20ff440c841d0eba11cc15786630f1d046e00980cb00260f8c08d863d0aa6061c89f411b8c8e004c70683e307fa174c0ce8d131012046c3319167157a335c55f4647806a004a31bca59157e29bc20781908c5f4bec792460f9412281c4fb903913f117f600985ef87e643da2f0c5ad0b8e194c23d86151641162651f8a2f1a663b644318b73190606e4169454b89062fb44f180df131914c63fd80df24760d4c15f83d88a031fe42e385470b5a1f744f186d52475116e7d489330873103c01343fd9626004a1f4c69705290a66332936d0d1d0a5643785c7021e2dfa0d0c24f214905f67348b2e82bf038414c8354810f0fa48b5822902bd00ee2c685a308fa16945ab81ed0ff20cd401d887911a605f43ef401f8c1a0072009ca89002606843d8801f010e29e453e862f003b198c2c69287123a00742d185ef05de306c22d8bf88027021c0d083fd052a004c3ba801f14c23ba439d8d09206e3abc3779203046a124455c89b11b6e14c2009c775002610e439c8d7109fe48f49b58e870a010ff61fe8a84852b06843ba854b03421dd414282950b1242445d04589a2920f04152850110310a563ba828522920a5429842c98cbe0b222a2c5450d51152e32081768a630b2430185018c8601f21feca89003e021c1fe8aeb07f614049558d0114f229f453f8a4b1466298454086c306ea380c6968cab124d1406043801f07fa2bac1fd81a114f229f453f8a4b14662a041968501082a105c28fc6c30e2632ac98787f9106e171a28dc65f0cd2180c6c990948a031dd441088230f2a197c2bb8f431aae190c04d43fd8342007c04383fd14f24aac4a08a7d14fe292c5308a810d860cd428688230ff2199c334858f0b22249c18b91631661121647f8215184d00ee3fb895300750ff63ba828507d22f2c1e186430c824d9200ec61f00390fb62c683ec86cb03c41b243ed8b4a05f47d542d3924e38aa0d0c1a115090b2632084a68343007c41a8a89010e12143bd801316be20440d082c90f2a29f45198c5907da29841fe910705a650f2164c77b10222d7c0d087530ea20b2459c807c890b007c41a8a89010e250453c8a7d150629fc7bc8a8112320fe45198445903e0db60b98bb10d8619a43338821035a0db4175832f13b5075e71881d70d1d0ffe017802b005a422449a43fb972a24d21fcd0530c8619047e08b4887db4514629864316f50a4615285e88403163430c911c81a31d745dc86df0dba05e442e401f803e08041f690d90eea209c82b8b5f10220a4468780d11a210fb600f820121b2021c53c8a7f14962a0451983b18b1a40e21b8c6ed26290a464138bdf07622092100c8270c6e19cc148413fa07a28f2068c2d326221d648078508812729b447b8a3e80672a8c51f90111411007e7c180d104021dec1b883f91d2a00cc1fd813f003e3dac8b38d10803f45241f6849b0126007c65e43fb8ef61cf469489bc874315fc24d83a087f31dec8e587531a222f849498f6a81a329fc544808714f22a0c52583f915fe2984068858d10422a043618e2b17610fe67bc8a88863729bc4ae8a5925660cd449983f881a30c6c3c180d087f3249c3fc41fd968207f21f5c5c70a8e11ec4ea848519510e8627f853083ff07fc129420184022a121b8c3e917964f042f440d18c6e034418d86730c060c5428383eb054a05bc00c8107077a0c146da43478ff23e9c5a6420184022a2217bc5690a361f0a100ced1255629dc1a3813f010e29e454182f7103e19ac76881b90b1a1dec3988941149610542d68a810a5a080423985a30b4e182c06f8bcb146508063bd808714f23924377820f0e8e08dc575923b1465002e367847308ea3924472820f0016080462542f7810e0bdc541434794fe3b440438a791506120c39889411496105420b8f79103e0d1c0f6858d0cd626bc2a3845913aa1ef415c8ea6868f1a0c136867715010bde3bd87950f2e1d448e5923d1a2239247b5820f05ed0c6e688867301a2180c27f816900f90bde1e38bcb14ae408c76c420d9362180a0fec2f70f8107b62c68e8083870ab4251413f8ef60d2c31b813f07fe13fc8a441a78fea0cb419b8d41163106663ee87f8827f18dc40c41138c324eca068c6731ac9029e3bd8819078e452424f85bd01ae17f2043c1131512066453e80870cc636ea043c19914c2044c54480a714662bac043832f01a218f409f87850e7620641e381a68333)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c7e98c26829700a400b86a907fa2afc009814b02a7007c55240658ada0ada014c01700ca06640148a5500ca288c1c48c1907fa2aec4aa83a7002e047494c8a3d0322054c5508ac70b161e5c9d78d6304961fcc3648415082e23ac8b483e90a8e22ac298419187fa2aec1d3808702e62a82032c02914aa005c0c883fd0d5200a452a8abb074e004c065806483230ff43548abb074e004c043806582e606f2014c01700ca00a40cc80088053019439283a7002e0ff40c8819907fe00a451782bb02a6293c52b879708890aee009866317120bbc0a58a4f0c1a31420ccc01322063b74581906f086a4052014c3fd002e01940c883a7023a06640a9802884eb154c50940298e4a0ffc806905f1a6200a42a385c70b1222ac0ffc32d261e20dc8b487f90a621f72014c72507fe00a20ccc72507fe0e9c08e915502e6021c014ca1d005228da0c8c725074e04743fd8a5312a228840c88a3b065a0874014879d024a1eec3b080248323288400980491322032c76e8a8f0c1643a454f4029a0be1c943fd832d27da087465f85472046062445583d90576275403582750f8639fc263802880cb004c1f1801707fa1aa403280090092032c0de84f30b1a02b43058b29151d01961fe86a900ca4e9c52940658d520e9c00b801300ca05cc0de80cb010d061e603816e82e7198c0b940878296004a032c01307c6005c1fe80650092032c3548a8f037a13cc2c6860b1651019600b83fd1476004c0a583fd002606f44a88e7d103e1aa49f6832d20be1c9433581ed040216342804017802e021c0328a59144e05765378335081e494a032c01700ca295408dca6b081e03165b98ac680cb0ff4043801702ba292452980c5149e40346968fa90b5a232c2e389f9142a24e460c8a570f2e1b0c5b98bb1090a38d4032883717ee1d0a062c3fd02ba294c0438017018a004c1f982af0cbe198c31e811a82bb021c1fe801702ba37540fd923118320abc334866709520c547d48e73166238fc19a840f15fe12942e38a25048a042c41b819882e71834698836b10ee0fb20aec08707fa005c06281fb0322103c00983f3055e197c9bb86630237206489f86010a0e215a062cdd51a023ba45348a6b127a28c45248a1713f636fc7e78e6d201a417c2a381730b8d02b62c6860d1c51005e1fe80ad0236005c1688663157e0314204815c818b004c1f18d4b03fd005e043811b0b3a021c08d8dd52462005c52a8a4f145e27e450a80e5197e319c3fa84231fc1005e05683fd010e046c0628dd524620e9c3fd8187002e4a645038a3d14463ccc6408ac7057e09041b64017830e021c60c8dd5002e27dc4fa821d246e183a00bc187015a0ff4043811b018a199c6ea923120be1b5400b85888e83182c30146d5815a0ff4043811b018a19a46ea923114260cb428f8a24830f021c08d8a1d1e7a2a8c59189d2815b021c08d80ad05a2061c2cecac914b2289c5528a41002e282a168c01307c60fe433f86430c8201f41529167078610bc832418787fa046c0438c19018a061c6ea8a55149e28bc4fc8a1501ca08748f48cbf1ff639b484487f5282e27220c3c3fd010e046c0628dd505a2061a2c5cac70f2e3dea2a9ced913a628fa1b6c58b18510b466ea9231190640342c48a25158e08748c18a08830f424c9188aa1146e28745008fd5065a39b4499900d030e0daa062cabb14a62a7c5028a3b002e2882056c08707fa046c1d391d7104610240ff80c5015a2a920ffc0131602459c0828464815b37548aa82ef104648c406280ad1542293c51b8a1d14023f541b58417065a39b40c3c54702e71f742ce41538c7a19fa043c15307fa061c0b98087159229645528a0b157e29bc207838b0cce2b44361831a810f0ff4043815302e6061c16884bf04c62ba45ee81fb0cd2199c1b68433062a3ea42d6889103fe116e739884086db07ec333866915d22f7425483151f5216b4272889110f6010c0ffca5514ae1e5c36190e703fe06b2021ce73166238fc19a840f00850c565ee8a6b149227ec536879701f2439c032892717ee0faa168c66303f7294c5348e73157905ce15781538026054c1cb83fd030e2ffc0828b0108121aa44118663157e05765b98abc82a70ff40c3800907f605cc68082d108b60c5432f86690cce12a42a986d51f5216241b684e51d26054c43d860303f6057236ac00907f62b2452c8a4115a20dec28f436d87fa00241fd8d0108b6154c57486670cd23ea42c48091113a1b5473d836d15fe295a36ac81d0f2e1f5c1d98ac707924c3c14b455394d629bc5188a6d0f2e0db2254caa50867293c5328e7315450c560b982ae85a302b433182ae815b2a7c2c680ac82e7061c1fe8013074e06f406286a882df0c54301816f003103162c680ad0c1a198c943801d07da207c43b83b8815b002455d8a53140a28ec59b832d1fde3202043c173010e004c056839707fa061c2f280590e820b443218641143e01f4062918685a30b44366428b94d629946168a6282e7021c00980ad07e60ff40c381730c162064157875d0cc62bf43c7417382e610cc5c486631b5a0a2c00e4433a7462a7a145cc3d1b5e25d20b9ca6914d6299470d8a62810f004c0568397030e01640438bff020a2f1c58084330e823adc14740ad80260ff40c3855302e61904321807d16062de419082270952182c02c86a90daa) (ReplayFast.packedGroup 6 0xcb400489690ff6005c08e8087155600745168ee9043a32fc3948351247648dc0738314803b0ff40058acf002e021c555801d15ba291c52f832d00122b144b480130d5229d474980b71536015453a8e93073a0cb456e8acf158a25a42ed8ad7025244d407c876113aa11ec07e80d7109a053403781d10212182c474868f10a21a5207ecbcf1ff61b6c22b406f80aa0e7408e814d1972042469188e90c06103432f806e816f1c9457287f91bee152a00ec00b15ba291c1fe8a5f065a0024562808715561634859860d01be0a640e9811d12d20a543888ad6802f0ff40058a1115ba2b3c5238a5f065a00244b48017155604a407284231fcd005e00583fd002e18f43238013140604a45bc8c46802f002c5088a4707fa002452f8ac51c622aac00583fd158a0cb456e8acf12d2004c32384bf14062b5c0948b790d861d7440c860b0532074c07e400b816e004c005804907320fcc08e801707fa3dac828860b003a1bfc608401d8126198c9438ea505de1a3c7d5817b003a074c3794093953e16347a8400b8012002c05b811d002e0ff40c1809314de2afc52c840f1b5e19a42528dd08127005c00581831a02002415d80b707fa0454774927102a6285c518893d14921ccc11384bf05023dac3058b2101261e5c12589d3164e1c2c3648417201a2942140c013078e2de41a8849b1ce1089e0c18747206d060e3bd80130cfe304432082d6822b004c1ce818314721cf408a41838d52004c3bd89a1206e060c0fd856d03ae05747b58c11046a0c8411392cd21b5075e387804b05023b6c2674153947623dc53441478c7a004c0cc8f6b16f2127c27f81ee80170ff40058abf0576054a005c2bb07fa051c774800b0cc6320c52b81731545002e00482bb07fa051c7748a5314762534534832d20be455449985470b5a139c45588cb001612fc55e91f11cfa02ba005c32d07fa2a7c2c687f912a2005c0058a8e828f005c3bd8013016e051c18b8663002e1dec15d881f0f2a1d4491e8e4918ae083c0eb8ed8862f005c3bd80b700260c5c0a3ca390e7a015468486ef028e124403a431787fa28ec529832d05762a7c4a88009002e2a3c82a915520be24cc2e385ad09ce22b40fd800b90e208042c6832d0ef60e9c8f085310c1605f400585a28577021c05b428798223daa135c3911dc9064e7758c62822b304408a415d80262de41fa843f006e13fc2768f29050d02de0c980b707fa29645058aa5157e005c00981ff14820fcc2fe8f6b144e182c00e82d102b907fe0728ca323060f1c13540b7802607fc1f983fd002e3dac05b8039982208e401c40b7802e004c0ff877b016e198c5c4881f190610243ca8021253502de00b801303fe0fcc7b5860b07fa064c05b8dd52462294c5028a21153e253482f858d22aa168c2d2847301b6038c724820f14a6393c55e8e7d04de2dcc6b1830f082e14d20ffc0b703260ff47748013002e1dec0ff82bb1822190416b8a1713f628c4524860b24e2024c3cb824b10c61fcc61442d78af2141432c42bb9ed619fc1e3935e84d73dac107860b26aa39220ffc0170ef6064c05b83fd1dd207fc331881f274e05cc79e41ff87fa281451d8a9f14d203942c6909523c1064e00b8013007e005c3bd8013006a356c24e88a914062ecc31e865117c243cc0c940b7802e17f405b4115822a3daa0c1ca93149a39cc531414b8b5a23bc13640b78296005c0cc8183016e083c11a81d6830728bc51b8ed915fe060a0ebc00903ae340419693a70d51075e00b835106aa0f1c0c48f6b0c16304462c8663274e075c79e40b7802e06643bd83fd1c923abc39e85e5247a4bac3a887950ab6156462c80b70b9d06660098c310069060e0b986a91461052e1fe8a3b130a0ff4529832d12a2005c3bd801320be4fb40fd8abd1cfa135435491e11ac64554734860b1a2616b454f8b210ca5010e83780f1047a01ec3ac86070a0d00a600983f3020218f489f401787fa005c08e8029008625745648a59157e29bc20788230cd2199c31b8aa515a2046e19a86c322ba1fe45a8858f062d010e0218a550052046a021c013002e052c0248725005204740cc804303fe40340c189391492293c5268fa91a5a120c2b685c70a8e133c423804f0e4e09ac3f1872e83070664014814b0026005c02481ff201a010c392811d071234c482f8547108e013c16b8e7308662f3454940438332004c00b814b00921c94014811d03fe403402189391492293c5268fa91a5a120c2b685c70a8e133c423804f0e4e1f8c63985ab0d2a060c4ea404380260124806811d057634c482f80430b8e26443058191127a2994531836b8e5e2ca410a883680871c948068d3120be171c2a385ad10ee211c4488043009e0b5e5328bcd14c507fe16b8012833300a41fe81fa82970ff400b811d00520024680872507fe06640a581ff149228bc5278e931f5234b4806930f0f9a0f2410f8ce483ff052c1fe8017023a00a40048d010e4a0ffc0cc87fb03fe3ba49169271142e28c48119237247637dc8b483158ff2152c49f41ff87fa00a40048017023a34040cc814b0576098c39283ff201a417c49985470b8e16b445588771122010c51881ff14c90aee3318b891b5e05cc6d6419994a629a44998191881e129457f414b810e005a014c0291592005c009814b00920e640658edd152a2a945ff820f0906)) (q (ReplayFast.packedGroup 6 0x16aa009cbdd0025038e2eb8585262a1b0435386ec80273d9486a930f01961fcc3fa86c301523fcc0098a0881973d9486a933f08b220143fc80b7866627247d386e080eb002c3d88a45126a28f45238d33027e28fc05b8a35090644cc3ae80cb023a17644f6867300ea28cc41681eb125222f435d4075945e002408e8a13164a32b448884ab0f2a28c42e78f430aee01d2065c00b147e28d409f8d33148a4fac51e848322661d7461382c1126a27dc0048a2f0196098c06887f71f9e276431580e319e5034659487f925ae069a065c9f7146a28fc09f8d331466284c6568745105a38f455840b78016291c5228a2f016e032c30b858d001624d45228a330f72270a065c673267228ca05bc00b148a02dc5198073905a501419393c50eba33fc3ca84dd03ba01ca05bc13f0bae161451f8d33147a28cc02b8b25195a20b4255879509c611cc899875d0fda2bcc18f8c1306e102b63709133058205d2043c72d043a4c3c7b290d508ce48ec22c89c908d901c616a880080870fec4f640398c02141c6ab40138026116201ac3e1016d004e0728ffb100a169c57a80128053002c54340138ff24b5c19883331391002e0098b130015005e359801903c6113a005c013006a005c5c5800b20a22b0457080390cc60b2460580290c7a4dac28387c8807300d400b80131716002c57080cb181d007610a826e802f004c01a83f3002e3dac01c807115c22b0452d8663015a007200bc071002e29c4009811115c2021c56c4017806a005c00980ad07f219fc16888091822190c1cc8edd045a010c5ff40ad806a01c400983f3014f2b8455380ad158101c6009803503aa002a01ac0710026044401a40718016029c009800b171601c2066c0fd159d01c600580710012002c00b913b0f621fec5ee80cd159e297c5238a2d15562b5c196820103da325489a89b4819b005c89d800917ba002c06687b10ff6198c00f8ee9146e2a845278b231faa1b7c370832d25e60092066c00b002620a400b8a3b0eea35dc06640a7802620a400b8b5f014e2f7a066c0cd159e2b14516893714ea4f1c555860d0b1a3cfc3688c7304022c8472c89c8819b1ec49c09107003e2992053c74b16f101c6009882901cd00766d78a70802f004c0538829003a005c39d88ba803b004c41483f3117e2e0200bc0a7002620a4706801707fa029c00e80cd00e22b145678a9b1c362aaa038c0a707fa005c06680130f6201c433b40cd8026033441489a080e3007c55d8a3b157a0ec45294017814e005c00ec013064e1cfc4148bbd0799005e05380131052005c5708a47159e2aac6f88a1115ae4c747dc8cf90722039436185910c1601c200bc013014e20a43ba89a100260ff433b858d002e1fe494c80f91476386c51a40179a66005c361801c80e30344038881a810b0394614861f0c46169c8c1821f10ba0214085812c81fb2aec52a8fe514d503e68d78a531c6227e2073c9a10f1a2ee46088c0c816f1acc22840b58b1a30a430c86152306328c15f81f4814f002c1fe8ac115c22b645698cdd0d523b7a043cad30f2e323a01ac087001600d45708ac115b247fc0c186630605021e005803514522b2c5708ad914b62b4c3cb892a806b002c01a8aa715c22b045218ad914b62b4c3cb808718b2060c037408780162b645708ad3065a2b2c0a086a900df39cc538403580162b845608ad90026066456980350f2e0ba40098a0316f2002c5658ad9083a2064239875d1951007655d8aa11c8a281a00bcabd15463914504400b87fa0074009801707e6002c01c8f6a807f0e640f280fb02a1002e005806f145a297c1c4803f07fa2b743998aab003a1b3c00b8ac50026163430690b30b4611cc56b824b1bbe3924377820f0e8e09c41378049061e28445fb812101b6049c1bc901d0d2a0cdc2b5895e80df007400985ef002d00fe00e8013007e005a00ec00b15ba2b3c3928013002e0fcc1fe8a5f003a28b41c4806f1556021c56b81290d86092c3ae89d310321edc305864104de083c36d8338810f0ff4005806f15562b3c52f801d145a0e2456e8017158a25a40098e1b0b1a183485981ed1536168c0e9804908fa28445fb80db15ae04a407c88530ec619944e7406f80162b3c56e87250026005c1f9806f0c7a20643ae802918020d9a037c00b159e297c00e8a2d07122b74392801712d2004c56b8aef0d86092c4e98799006a032c25f804914ea284419a8de5203a39a4258840d021627a200ec00b0026005c1f983fd003a01bc009839707e64b04608406f90321d74094401d802e004c1cb800b07fa2b1400e8aab016a42ca00ec0170026067401a4017802e002c1fe80130ef601bc93b818323c2182c00e8aab0b1a168c2398e4903de264c29093110c0e1acc81a401d810e0072037c01d023a005c3bd800b148e297c196800907fa2b140098199073a2aac03780a714720a0414340a78ef6004c4d0818307fa002c0cc8ac515ba2a6c81b856d03ae05747b5860b1822190c63d8c570cbe48f460a8af30c123a54880406f865a2b744b482010b1a42cc30685a301be074c14c84730dde2b5c1d7873d153615b423a869507d20934379401d802e1dec004800b14be291c1fe8013142207fc5558147033249dc1d183e3014e344c32782a50cb24c4435985090ce2506c6a182cd0895005e0058add159e1c9452383fd14be) (ReplayFast.packedGroup 6 0x7dc4648acf250e2dcc806922f05d63ddc054c93b015d01d6009804100ea00240708ae9015101d6009804101c2002403a40e18016291451d88c7148101060058013008228dc5508aa9154a1d7c53c8b231fc228740de900714c9022e65f84f1017a19b42fb408580164a42020c00b0d06004c0208ae9011602144aa8acd15222b245678ac71d32320c86a80051eaa40ac41084d700da136c270847b0372212c47d88b911064fc40658419108a2144917852d099a2ab4027838501b1032e41081b9011e3ddc17587c110c61c2c25986170cdd0216005808b0082004c10380848117002c0098ae900821a0c25f8009010a25545668ac9159e2b1c00290d51eaa40ac74c8b7308f6207c0dc88b5016e10644228851245e1c2c3e08c1b0496022a05bc08f1eee07f2042cae9015201d60058ae917ba462c56d8ae315aa47044109303103e1b0c8f28dd9037215041f582d31d26276a020c00b1cde004e0048041150a002c009804115822a9c03a8a9715be18845218acb15a61c546128b290b1e038405b40758082004c553800b15a612fc56f8ac114862b2c03a8a290e7e0c9c52d8085141a015402e839d05062ebc33c82591d6e083c8948b53077a29c2042cacb1582039404280b780162b7c560862110060f4c86a8acb1ff6053203ac6c30c4226dc10e8717028a1fdc198833321aa27242d14041801601d451b8aa9000a2994020812d15d5010603a8aa100262a7c0208a8b0f622aac53c800b155228dc7b28da912921d5423d890f1142135c0028a650e5606f450e8fd51f361b8c77b804d0dea02c4040928706a21ff464a40758012002c00980410f6201d44aa8acd23be2aec51e8a9121aa200c3ff83d315f62b3c23f90ed250e167c2d580e50de60dec52a40758016004c0208075016e4c7424183ff01522b8c56a8ac30d8637641a387f715ca147c311928681533d9405483ff01cd02a63fa80a880eb002c52289351476291c51a862121e2120c943876b100616ac2cf818913b228fa028c00514c90106004804100262a7c55084bf0f622aac53c800b155228dc6d4875512923d9423d88a109ae22444258459000a29940de8a1d1faa1cb43718f9b062601441378e6d131a1b8403a800f0f520cb412b8cab13b219a44ce40418016004c3d880410196255456691df1576435440187ff07a62bec567851921da4a1c2cf85ab01ca2b1c9ac86f28197004c02084bf016f1ec400580cb1eca435405b92ed0152039c3898abd02762b5c8788755250e167c7f3855d01ca2be434a40b7801643547b287f50fee0cc419980b713921c4c09d85a28197002c4b28ae315aa2b0c38986c3261e3764088851f0ff244d4334825b250e2014741862308b102a63f986c70d8a02a40af40418016291451d90f1001629143108a470b3e200c51e876b250e24d43d8813f147e37644ec85470455004e0098acb154e290c0658a97266a00240058ad30e2a1b0c56f8961008216442c78147169a085c3298153043e053431484d682a718ac2d5414780162b7c020858f0e2a3094070c76b0ed24c3c07040418e2a0102065c00900262b2c55380cb15a61c5c0a38a2882a319cc4169405262a1de468c414780162a9c56f8a85105a50143ae909f0ffe19cc305931481972b4c56580cb028d05362c889c90b55051e0058a4315be3d940058adf1486435400586c315be258467585910b1e4cfc26b930f0ca505061e988008197290c1968a5a816f4c3c3fc8f6521aa02da009c01315422c8c0658aaa825b06f46f340cb8016252451b8aa915461c4c0028a6505ca3d94065812982f2369c1ea8cff0ce6200c1428740822b01b422c88e10b9615cc23b84ad0991032e4ec93ed149d01d60368459118a172c24393ee8027002c34187b100ea004c4aa8acd159e2b1c065800514d6045450389ed0bb219cc52a850d27da29fc013882d03d64cac20486bb0b0618e468c914d19fe0a941928d9105b104560058acd1522001453590d50f620394358867301f20454614860b0c0604860b48cff0509045600580e5159a25549d883d308b220140f98afb0ffe182c01c40f98c5211fc67c40cb80ea004c0058acd12aa1ec4065811d13da19cc99c8a7e8197002c56690d512aa1ec450380e51286021c3058d190ffe16ac1588858810f19cc2eb8585262a1ae4301882d265d004e3d8868300ea004c98e80f9010e1b0c98e8bdd01960024987408792b22a4c24180870fe61b1c3628bed06b63d9407040f980164c7434187b112ca2a649ce8ad50d86021e613821d042e087c1a387f715ca2014034884711b2266c4b1818d2022013a020c6c3068d004e00980870e261cb4020408780ea004c08a80f9010e2b5c3618120824f1e548fd412192d24c3c99f8f6521aa116440286e70ff1021e07c930f17ba3d9486a808700821b0c0528ea105ca136c4ec889327da094c68684ab12ce2852020c5e30b0a289439f805512ce13ac25b8c1300822a0208ac00b15c62b5400586c30e26259407c811d261e0b9408887f90b2220dc52e93ed0529044600580fd865a297207ccaeb1bce4ce44b3805d18764f9a073d30f0195004e25f80750012039c009913b0e262b5c0398a80802712fc00980e7801625945078ad514ba039438986c3065a1fe40a2930f16a2163c9d88805043a087c329884700a650dc26b885d1a82))) (q (q (ReplayFast.packedGroup 6 0x23a207ec00b0e26376436182e5158603f46988a5c822b002c56a871300e61fdc89a8dd90d860b945618a731a5a1394048887b113a297475e8b311c7e2e24088c24f120903f62c9815480e7002c56a86c301fa1fe2012c40911d1003e005868300261664007802500e62ba47378bdd022204a456e8115235504a63618f650ebe32c49f48b9b1002350410b818d16562d5208ac00b0222001493381f700162ba47b281a68223002c2cc868315d22f7400292671eca098c5688ad70ebe32c48d58801031a0454381811113e2142c76487c30f2a019c4d3889f0a0e14144c686b31bba02e208ac00b15a232c4574875f1002063456b8f6517ba098c0e984db08f6229403387bd02520ee2039c025002601cc08a871317ba2a240ae8633146600145308cef0242180c32f867510461ebc00c415d8e261b0c17280dd1466369c0ae89d8822b2a04039c013105a03240398a4703fa003c012801312d21b0c389800514ea06ec2e881d1153631340fa83b7022907d650886e71b45045636187b10d06135c0fa8f3f0ff20ccc058811508ee12b4277846883eb1fdc0fa407383fa1c4c007882d004a004c5ee80c90e261b0c06e82e5064e20b411380731b4e27640d2866d27da13744118409149207fc095d1fb1912160c6c44073844e1c4c36182e500e628c40dd89f7025608ac4ec412b83fe174441681790c3a200c1e38189030a057c09581090b9e0c2c6bf9412845719b44118417145d089e103821f87a2184a103cd1f0e261b0c17280a513b21d0c7f541fd801e0c9c4168025002628fc00281fd14da18cc677812109ba180c00a86a50cea13fc1ed41fd804a2b5c51f800f002607f4039931c83fb001453681bb1412369c7b289590d0601cc54985d103fa081c3ff861b09c21164441898d27e2036452b42078ed21b4c22c8e6d131907f64ac8c4d03fa135a0ffc5d119fe19240f483e102be43720fec95903e61fe40fac8ef042e325a0f9c32d14ad06ee41689290d3a45320aac00b0d861c4c4b284e70b5a242c05887f9226a23bc10b8479169503262e886330ce6391c82786cc804b002c522800f00262a1c005868315aa1c4c3618ae31bb20b944b280c915b6462c5b9881f037216b4012826c8193002c2e881d1153206ec00587b115aa1b0c38982e51bb203245a586e11dee14640fa800b12ca139c2d6890b01620552064c00b0f622b54361871312ca085c0fa84e50b5a07cc43d88ef00d212046a087f91c06032428786dc83eb002c9f68a5c83e7002c10f821715aa1b0c4b284e70b5a242c477876f0ff20bd405841d1905a038c8ad940482ab44d43b7402594ba0cb46b181d0801f07cc0128013001e2a2456b8a2d043a2e6c56e8c950eba3cdc89d8467000a29d47b28bdd105a05546d3847b114207747cd8a9b09862bba0aac63302aa33bc045c74501c1003e01281f3001e46ac00580130b321a0c89d802503e62f74007808b000a499c0fa81f78c6619cc0c386010556107c27f92b683eb002c7b2913b034f2f746d381539a5604a69f6924c81173d945688a250ebe32c410e846702a61c0c22c91550116069a007d13b17ba004c0078a811eca0014530812903af34ac0aed3ed1495003e7b2913b17ba1a0c2cc882d001e1b0c17280a502ba13740eb874501c21d7467f87ff169620040bc8703042e0d0c0e884d682bb17447b281a503c619ec4ec86bb1b4e18ca070c82d09ba1f9c3f4857d01c1003e2e8882d0f6244ec5ee80050b322894536821d03ba1b8c0dd800f02b907ce0058e6f03e628c40fa8a32837718cc0dd41f58026174451f8d33227620b40ee8745195a1e546e9914d02be4a948898c8528250556416863319de413c0aa86750d4e00620f9cf4f148d07be5098e41145d075e41681d683bb038c88986450ef20c940ea83571aa613720ebc0e322b607562c2940301c500960058ad50d862b8c5158a4522762c546ec82e5004a2b6c2f5918b16e6274c40f81b913b500960058a4514562b547718f370a321ec40ea896501fa00920eac00b12ca075472c89b483ab0f2c72541d38eca186c3ff408b984240fc10e8fe10dc63bdc3f987f5131a022c2a341a78e4a069a0e8c8ef0ff1069e7aa8da722aa1d7c658903f0c36136c23d84d7114a236c460856f1a363b243e1821d04f106761a087e683331d4c4d987e905e60ca20c1c63f030d04ce099915082f70134a1b41758cc6351c308875d036505c6251801882bf20b49bf86ec82bb1ffc30e903f0c363d9426b88c109b62294449845908f608747f080030dc61fcc4c693ed179e171c05e866b1609003e3b58da70ed2136c452831309ae2304449847b043a000c137902327da09143fe85c711de19ac48e4003843a1b8c189826f04ae003c00186c7137610ea0a9c18b031a0d620a6c1e90069051e0c2896c80eb06343af81110fea1b1c499807510ee225c45688e70c5a01ac14b83d7081e22c471f41458cc631c2020c04d008104fe1558186825b32c43af8801031a45544b789710c3626a439282bf061e1b943e182e1098e27ba088c18d0dbe350415f870281c30c7c00c404188f6135c43f886927e203b2009c00b0026010490940758b8e0ee40928ec88083002c00980470016004c574804100ea2b348ef8abb147a2b24563817121aa40ac07040e78b1a05f2070c00b15922b343ff895508f6) (ReplayFast.packedGroup 6 0x2c88f40478016011a128c00b0b6d091600584fa8457002c6b541c180160702110c00b23ed08760059212842f002c34d41fd80163af209dc00b027507de005896483eb002c41841d7801620ba0e8c00b106506ee0058a5c8363002c56f41a1801629120c9c00b141d05ae0058aa882bb002c56d415580162b520a9c00b158504ae0058ae28253002c54c411f8016197208ac00b159903ae0058a2a8193002c53940c39486025405e800b15822b8429c8a5a817b07d409086b30cfa020a04ac00b062100463b58c908007000c51e8011002629fc0058ac715922ba45678e99012a2aec5b98acd103e06e432f8409000a29ac7aa80a903a6369c8aa922f20be4932054c63300ba05bc27f8d88812b002c5b98acd103e06e47aa8955195636a4134922f011b135c7bb82eb119602a202ec6330c0100460018a7f0022000c563801300ba44ec0e892ce80bb002c02e8011105a000c5668acf158e28f44aa8013000a369c5358c1b03ba2a44046866d14aa4a642868e690b8e16b444480c10b2a1fe47a6922f0c3602543ff80bd01860d5438090c911350306178852d103a0dd2046c82d03ba2a440ff8ac7103e208c3ca840914aa0204184831f064e0c943768a232226391c1258ab7140d0206416812a80bb00440018a3d0026002c3198acd000a29ac09081f50d220052012c82d019100460018a7f0016000c55d8acd159e0044387913b064e05d40018acf158e2aec00980110e1e44ec967805d1956281c3908955004a1fcc3fa86fb14aa3f3c039c27706f101762e9832700aa0e7402e8c1702b90096005800315762b345638a3d002616640028a6b03e604848a68a5525321fe46d8800b159a36a4655850d1266171c272922f10ce2224775862504461ffc5e780c101d643b408f8025077d00460058003159a2b3c3d88a3d12aa36a40088d4723722bec28a909c8023002c0018acf159a2b1c6558a3d000a29ac009895503e604848a6916b14aa4a64008850d12661b2436585c70d2e02e40dd81148023002c0018acd158e28f4009859914aa4a649ed800b159a1fe4655850d1266139477585c71112219c6d4922f0c4a1ffc28a801104462f3c06080eb0b2e118c34690ed02521c12008c2410d19003e19686c309ae136c477889d042e0682001c00b001e000c00d85b71cde004456a8ad10eaa00147b28da9196225c480692670c16061c16d89c727da295a008c00b001e000c00d8ae91bb21b0c1728e6f0b6e00447558adb103e208498186690a8e139c44f88cd00e60e9c4ed832d13a61fe40b5933a80e7002c007800315d2006c36182e51bb216dc00985991cde0044755881f0cd2139462c8adb10c620848fb926704c601cc20781928023002c00d8ae917ba16dc7b28da902a5000e0018a810006003c3898bdd151228cc0058a87002236a453e40118e261b0c06e81d68007003c0098011000602040aa8ac50e262f74373808d14be069e6a78251169d0236361871301ba36a43aa84db122622e426b8459000a1b0c38987f914ea1ec452f808d08121acc1ba88e90a66093c06387a71b3a194a046c713011a106c1ba824f11de07d2046c8cb0d861ec40d2808d09ba1e9c6ee87051ac6118c25888ef0b96158c05c8cff0a0e18fc6c041558e26001436180dd17ba003c00980a505ca05546d48d2b00da19a469888d7104606c40d38a4903ee164c30884f10be507de411840903e9069e007871317ba1b0c06e800502aa36a469586691a621fe40d380131046102468081f5824246340f9c63b0eee05da0d3c6110cc1055638986c301ba05546bd8d2b27da294a0aac32d14a5020600880030e261b0c00780dd17ba004c2cc8a4714760b9475081550fee02047b786271462200c1e38145024245ac51789330b8e13940d388891dd6098c11086e108ba165c05c86a10377141c32f8608834f28bc3fb8a13164a092c1bc8463018e165a0aac00f1476291c001871317ba00440408f6f0c4e28c440183c71c5203f609083bf0fc21acc60380838a0a1822040ca470e261b0c06e8a3b0e2634ac6988a2e8007004456b80fd0fee000c7fe8a568007004c2cc800f0f6228fc7b28959157a1d546d484e101fa000c387913b064e05d477580050e5a11ec487888f04aa0204536895908f622d443787f70f6226644e38409083204841bc80c7021e2eac08f83bf078e4ec2001c7b102aa3d944ac87551b5211ec48780811eca25643aa8da909c2001423d890f08b221d40418eeb111e228426b88c10006095445a886f0fee1fcc4cc89c708320de4063810f0b2e1ea42cf8bab0dba047c88440838cc631642ca861105de1e9429f93d50f7d000e3f9821d00063e6c7f090230dc6020404187fd0b3d03f60078a3f01fa2af20aec28304b2359a07ec9590f6200143aa8da91eca29b423d8459121e03f40f987f9131a048404081150cce271c0aac37b14ad045640f91d70f2a02e4283875b0c120aac60340fd8cc61844040891c8023002c3d8800f002616645228ad515862b8c38986c305ca376403987f7022a0e9c07e8a5d126613940908011226611742cb80c1018e0d4c47483c7081245ac1e080b90556141c034cc070c11004600587130d860b946ec87f71266139c48584e51dd622bc435913512ca1dbc0348d410a2a0f641a980c1119e004423190ed0d1a2ed4094c11f103a)) (q (ReplayFast.packedGroup 6 0x8d631985d1044319cc366419783b228ca003c007032e473a0ecc8df0051065e39d8d0882cf2f240cb90dc827f18cc2e88673239e1b32091c00514e902f63b980e080c31844331881f05de4a1c2cf82028087003c03080431dd202f45708a85154e29c43b98ac103621884034858d0cc631e2034c12102460f848a6809b09fe1eb4034412384ce08d418f8c06817b02f454480bd14fa018402180bd14f23ba4014813f14c102f60218061001e1b3c05e8aab02562b144b48281148e49dc86a81670ffd02f60218ee900c2003c3d88123017a2af451d815312a229a43b981b314a614349f6823a8367185c2c68c2913d902f603080430246003c05e8221034205540758721195607dc3d88773003e06ec090832d049649e49f68ffd187210242a385c709ce13940b8889f119a21cc3ca8f391d76207c38580af106e130c7dc851a817b01840218123001e1b3c3d8862121e22d6440183c7036602f4350865f0cc608d205ec62110060f1c1618b590d9e36a405e41b38c42200c87882c30b3e4a1c5ac8ee9142e3b5451887211b522bec28c90ed0b4616ac3f980e5069e402437941238f6228dc0b58949153e2a8c50e87211b5232ac52793070a1a4fb410c8c390a8e11644d2887d0c4a09cc3ff90ed02460762021c06100862b845428aa71486003c12f8327158206c439d877314b60cb413786630c4206ca137c77304ce0f1c8a6835102ee083c29586f884cf048411a916b0cfa301c65386b30f5a365a12fc1b11486003c39d8a7116a6083c5ba404380c2003c3678043155604ac56289690502291c7568a7515124354164816790060b0c1e380bd8f622bec28a85190d1a168c32f858d0469010e0218a7d00c2010c05e8a79005204fe00786cf21e228cc3108803078e0b0c5ac90d50f62007c57d81210a2a14648b5868d0b56197c06b80e50c1227f428389ea817b059c5198051234200a2028c05102d5010e05e8061037a04fc4a8815314762af400787b10ee6294c196850d27da08ec30b858d0086306c590897884770484013840902e21eb46038187047608d20b8c121197a1d4c3a8809b0aee0aac28283e102e104fe193800f0e761ec43b9801f024204fc32f82350c0608ee3048521229904fe40f81b30f2a182c09f8752846b04840bac6090a0a097a05ec0bd02cf28ec0a98111800a29a205ec327001e1cec03080bd146e068451f8a310c4205d49438cab22ba0244272889d10f6044205ec00f0ee61ec405e832f000a05540b5801f195634b48ae84e510f606ec0fe8e3f15fe33d445840bd801e1dcc39d87b114ca085c5d286f11a12007c23982350b56443c072923d0a0a13fc4fd839d02cd01860308a8500c2003c52180bd1dd22b84538823b158102f654283430681018605e8a89017a0184774800f14c229f40e885030f2a1eb440f88210cbe198c204816f03e60484834410f8c7e01f205ec0611dd202f45238a3b047628c205ec061001e043c5628a2d24ee3b9c54d812b15ae1c846d489690d9e1ec405e8d4723722bec7f885150a32341c0848ab10992197c50884ab0baa173a087c0611dd2043c1108153047708ec05e410f801e099c0078ee70f621dcc05e825d04762af44d18a8f14a628848f8832d043249e420a841711d60de44d284e504de0e1c439820f021e4504a0d80b88477003c33187731712207c8eb84090f2a4a9432d823b1b920f841df42678f6224f45368a69142e1c846d48cab0ee631945318a49049634c428682190b8e11ec4d285670c4a0e1c17141a3850a03520cec7950a0501860d18a33034600a400781a303a2237c1aa8061093e125c39d8773033a2ae468484dd02ca464c59e40618e7612742e98d5b00c22f241338f0500fa32ec13d8f088347068c51f8a3b0342291c193800f0e7628bc0ba8cab0a1a34c404884e5113a21ec05e8111945e28fc0d08a311a02103c5988e3f1eba044214bc24f052d068e0d1812b064e003c39d835903fa0d0e1a3834286b32e9424e88210f2a1dcc13f43558e762e920d1c355001e068c1a1c3270e761dcc5d283431a12311424f8ca7229a2ae40b286ad077e0164217828e86ab0d1c00741a3868e1cec3b98ba506861bc46848c45093e083c55c800523260c9c5348a751492408c0ba83c70c7e26c40d18ca71c1e111c68243478e7650aa1a1c7731619003e001800f15090506952864a8027028c3d58c88801f000c570821d068e004c0618003148600945658343036205045698a5b0ffe06c44b0861b0c3a003a1a3c0130186000c0d88acb0ebe2b6401287690ed6290c1a3835514b60e9c5698acb036225846d3800f8a1a0cb4361800e86ab49ec0d8434795962b4c36181b10ed21dac4b0861d000a296c196850d001f003c3fc40c38006030c5424343800a06c2061c003018608721a0c7570361030e00180131596030c569400b80163482146c00b05190ce60058c7e8667002c58843318016179a194c00b0ca90c5e0058860862b002c9334313801611ba188c00b08050c3e0058b8e8037002c00d43038016462a17ac00b168d0bce005925a85d3002c5db42e1801644f2168c00b21090b260058f9c8577002c91042998016393214ac00b27350a1e00586b0850b002c203428380164e72140c00b276909e600593a484e3002c9ab425980164d4212bc00b24290956005924c84a7) (q (ReplayFast.packedGroup 6 0x532018c00f008602840588196800f00c454480311466001c018805100521ec44a080a2800f00c451980311502010c09185d1020600c402887b1000e00a41cf8c1b027e016c0d28a771496286410c824b0a1a269461c8387021250044fe40078086040c01880a100a21a0c0078007010200a2081c031005200c45198043001e1e2439c8585024600c402885d70cf60a5453c858d185227f40f081170d72173c005810309a62fca081d42f02060522091c031146600c405080510086003c01487b10346048c0cbc5d10ee613740cb8f430412442c326919283471ec408e81a314f225044f641a38bb2279c0cbc4dd2549048e91880a3836629e2040c00f0e7625044fe8a7714961c7c1968d7b1cd2306c28693ed0b5a13944418d3b01b214b417880c10f2a30e41ba91d7021210243b9865b188a068a003c0070c8a192455c40318102291c09580a100a2010c0188421016205345558d4d142100c6040800f0086014405080d31536291c095882d01462aac30b858d185228440f581d9060208048698b210b46297c51691cd08ea0cb41e3803106a1028e14081ef04bd020605080510102068449a83a70086003c0698a3502461084058814d0145048e0d0800f0086034c51a8935074e08bc13980a3946e27dc2c68947213e324c96b896c8103048c050805100861a0c00786cf010206945dd84210cf602c40a68197032607dc09480eb02d603942c68c291f72186423a8ecf014617b20cbc00f1776078c41686cf0f62369c91881b3154606a40cb8c5e83532a2c50e8a010e3e200c3ff83d306762bea0cbc42103c620b42c1914d0746113a0a6c67b03c620b42ec811726561aec0e78583032a0ca2058c67b03c620b42e8805f0d764ff46a940818246028402880430d06003c367814d03ee04a40cb816b0b1a0804040819301ca3ee423a828101d617b40268ecf04d606a4051c1db056a02c444040818602028c04041978d060c3c09e8196829b048c0508051008608bc139814d14123534551414da462003c137882d0f6202f404087730e1e004c0d98309151628745279307070e2802040c4dd105a0064359831f029a2f240404273905a17640f58301063e473418e83c7255909be3d881bd0c2e16342d2802b0ac908be021882d001e174409e828104be19248898bc9064a09cc13786af23f61e544108409045d09ce41681eb2772473422880190dda10b212fc5d1027a20b45fe85b900321acc18f9317045f0e8c22641978ba220b43b9815f017a07bc26e8ff90d6e1f9464440d3850a034a091c043001e097c142804281a71ce4416822f0246065c02b80d302ce453421b8f08832f08bc2eb87890e72161441684e9285e12e41948019063e05320b3c82d267207ac8e686ec824708bc2eb8789105a13e419393c5065207a49c2814c814302540508029014228cc0028a610143059c09180510086003c36787b1014224d40d08a31032e28dc30b8285146a324c3ff82731005065e51f81e3105a003c33d85d100be1aec51786491c822ae450940a18246010c0f1882d034a02840288683001e1b3c0cb832f04f600140fb815502d61634142812920aa1b2c33d82010ee60ad40c985d9022e1aec2e7800b0616249425e42b581ca3ee4640835308fe0afc23d84db10fe22340ed85ed04450a1641681e30b0a0a1213dc1e3105a1a0c0028155061e19ec02f86bb0376192455c8e4101d5065e3d880c9032e09ea142c67b10b5065e0648a6d03c620b4050800f0f1219ec2e886bb0c161924889880317920c941e38197180a2f442e7412382460252140c73b017907be3248bc9222620b426e8f7f0afa4b1400c41238086003c091812b050a00a2091c1230c16010c0078281148e28fc51887ff0eba28cc41684dd189207ba140c1230c160144021925f000a20b4305800f0f6229b413d86450c92444c4018bc9064a0f1c0cb8357157209be1d18454832f20b40f5935d08a2285c2048d010fe1048e0918a33024600a409180510f620a0492e80431f8e035c68083528247065c0288043001e1b3c3d8882d024624d40d08a31146a09bc51b8c93213e251c139c3cf07a22bea091c273024604aa139c043001e09cc142c155019202f439d826684e7010c02887b104e60a06002827b927a06cc5324273905a003c137c5d10b6a3bcc5fe849f0a1200643b982fe832f065c021800f04bf1ce405e422f8bae161441690410d6e07a43768bc9063e33420ecc82d09f245344944171a7da0dec013405180a2010c00781d902e22a220ecc043001e01443b981210ce6180c31c8d1901360a943ca82b482e31dcc1a586b302e21374677863505ae3462028c05102cf0b9c0954051812a0144519805103b104ce4168673262a059c31c8bc880a3010c099800f0ee6059c0288a3f146207bc39d822e80a3003c021813300a20554064825f04cf03ac72081ba84bf1dcc416873b21061e5411dc1fd1041014600780430ee6059c41686cf0f6208bc39d8051000a43545b28a6d14c6285c11d860b1a32200c3ff82b1064a0f1c57d835708a2434c20487f70fe108ee39d87730ce60eac3008603247a1bdc4c987530f5a1f3c4c5422f8ee63e545d24167905a19cc98a8cd1064a3462099c0430266003a09fc7210e3e286a099c6330f1217447e38673046a04fc300816713ce0c2c11781330b9d) (ReplayFast.packedGroup 6 0x176452c832d0496086493c8d8f1872102408481b5009e2a940d9867315ba173c28688eb095613942e3870910e611ec3f98d930c521692027c5d913ce04f457b40018012098c0038a4115a2003c341800514de013c05d81bd000e29044ae8add21aa282c00186cf14b20cb428693ed02ea000438f80f902462c5a000d18327da143419690d501ca03045e287a10a8200043f985910b1e1c34127820b0445000686a80e51852169c3fc862900020eea091c7a105ca358c3f986c9122e0202060c4e50b5a220c4258d3b218502ee0038add000e013c5058a41000a000c4ae8ad1001e1a0c2e88a590a6e0cb428693ed25aa2a546d18175046a306c73484e50b5a171c43d888308f634ec30d80d90ffe03040ad850f0be502363198220809f001c56e800714820014537800312ba003c02781bd036601ce1ce81eb080a1dfc7e28d1907c203ba027c00714820014537800315a2003c52c8d8f000e290452c93ed0a1a177c2cc839d03d60474131804f1836279c09e809109ca2bc4446886b0812048a027c67303d618cc4f38cef0d72180418c85490031003e003804f001e07dc0d0815302aa064c0ae839103760cb403980eb049630e4086810b0256320c655824112f101ce00781bb009e064c13180728103136c26b888d025d01ce003815502ba06841c8871902a6006c18182e90102320c20b841519560adc2d686891096232c02980bb015d003e02780072052003c0398a3b12a22af455f898514a628848f88a05065a001410c92791af60de4086810b075231f46b186c90ca6135c3b287ff0a26457a039c00f009e40a4003808d126a28fc51789f71482291c5098c8304ea092c33486670fe61fd4039408d801e013c0a69029000e006c7748197011a1c743cb8c8316e60fec19686690cce10546bd85c71eaa09a423d414da052001c568895d14b2289c505832d0432006c12583790216043493c872111d610544bc8547134a090479784b4825f088c73686528223093c6b18379021a2782007c263009e40a4003801b001e3b644838a3b147e28bc4fb8a41103e2dcc20b84150cce151c2d688471196019415b8053015e1a2405dc373025d003e003801b04c6013c814800f12a239f455e8abf130a294c40f8b73065a06e420a8d7b1eaa01543b281d31b31003e003801b04c6003c1d383fb1b5204447aa900d0176295c82f8d31029902ee38c879716e602ec134841500a90446003804f205236a41fd800315a229642868cab065a34c42e3817508f618943ff8515213a04420bac3d310020b045a241118a1618948a687ff0eba145426a868d00fa197c0b48174801f001c00d826307f6003c0028a6d14de1c643cb850d1b523d541348054811b18bc38e879716e6207c33486671eaa36a41349231011a276a05dd00d0e321e5c64182690cd2019423d89db11920bac057404f809e04440dd81a11bce000c075800702aa057407b832d04960de40849279036a1c740a981f700360c0c655905f103e358c63e870b0b8e197c36484ab0d2e173c05d85db179e1d1c72f4111809e04740884149898a1f02088c381000e006c0888a3b12a239f455e8abf130a294c51091f1103e2dcc1968219037210546bd870b11d620ec0e9826c8223001c08889351db2241c51f8a2f1482284c40f8b73049619a433384150b5a171c4658f4704d202bc23d856d0c4e4dc2088c381022205240cbca57144a0cb482f8d7b043234c4806814d9ee2271a0a4c71d0f2e2dcc40f86690cce36a47aa826907f6023437a41118702001c568895d14b2289c390832d049649e410c8d7b082e105447586f30b8e0ddc23d40f3800a29ba050c6171642039a027c0090006098c08e80070036028402781f7060606840a9815502ba02040dd871916e604a41968417082a207c39e86670d0e171c15b8d63037a1a1459081ad0d921a5a027c11d01420e9c003801b0012000c131804f126a3b644838a3b147e290440f8b7304d20adc032855f0d0a28d42ba87ff1006176c29b847312da06242d58a36809f0474050800703ae006c004839d04c6013c4a88e7d157a2afc4c28a5316e60cb420a84091af63d5402a850b0d6a2d0202ac47b137213043e0404f800e006c08e80a107f6098c08e800700aa4b540798111009e06f2079cda91eaa40340798a5720be34c43798377138d03ce3cb8b73190609a403284011499013e00480030b32001c96a8da907f61b3c08e8ad1152a2964655832d1a6214342d685470de6212c460804f01e60ddc37a848b07a61a144014123800e2964196800900061b3c05f837516ee2f3c12783d3044503ce08e89891086182c1e98eec80ab00246d483fb0006047439e80550bb614dc07981bd0c42200c94383d3022240ac37a8af905b61a5400c855f280d0446004862110060f4c2cf928721e236a41fd80030d9e001c5688a590a1a0e0c57d40a1800e006c05180a1020707f40aa8b7302b9028e0038a3f145e29047398a3081430444680800700360024007800507f629b453787190f2e2dcc6bd82691eaa1002040c155000e057438c815300360b8417482b7062d01467b78d2d1a55001e00480068087184454f40318e72174c454849d1ab6067c27585810661003e5248005145d001e0038a850086001c52181b1014201440078031154e02046a68a0c81031dcc7fc83010842))))) (q (q (q (ReplayFast.packedGroup 6 0x2b64569879703ae2b040d880bf01862a9c31083a3100620841e38409089e11346a18c08818702fc0038001016a47fc5708ad915a61e5c0eb80c30746208420480cb0e8e036416f8d43197a0efc1ca8e5c81b349bc15582f9078a350c22940cb800206c400388a9093a2d6c20e860b10060f1c1e082c5089902fe0038001016a47fc56c8ad315c21e5c06181d71582290c4b081b114b6208420480cb017e2a9a065c00701961d1c06c93790de21bbc4c9849f256d03662ea8e6117d64692065c001000e06c4454849d1ea6182c40183c7262e0b143ff83c10eba196c37b82cd202502d600081b112c2290c0038ad915c22b0456980b5154e296c05fc0c11a62417c65585c6816f184467040b58002001c56c8ac115a6030c6348a970e3615b41318ae10f2e172440f40a988263faa04fc32d1af63d54015809e8143096c61a409fa0be4fb4007408f8c2e16348aa85a90182417c9f685c68103351c3ff8617153d019e5ac8948806740342e38f7108f5003e8aa81d3162d0006000800f01d6001c0ae81550342019c0c9871903ee0c0c095881f104206e40dd8391065a092c12088eb04ee30e2007c263000e00040ae81550342019c0c9839100061c640fb800f0d060c0c095881f104206e40dd832d06f6358c01980bb183639a42e385470d2e21f406c8e57030a4fc2019c1bb104206840c98391103e06e400186cf000e05740fb816b05a2328c05a82bf04da088c092888b114600ca039c303047604aa033c007000205740d080671bce03ac0aa8719001e0c0c095881f0cbe17640dd824b089230e2033c0010256001c181808100ce04740ae81550e3206840fb800f001206ec5b9881f065a10240dc84151ac6023c0b580731cd2455410083e90bc2037c91d82bf06a5023e2ec813d01c90206004800280cf00040648007000205740aa81bb1ce604aa000c0090001015647185f102b2172a019d2f100ce1f02000c001001e1a0c0038033126a241c51f8a471db22dcc40f81b900aa074c8aa8a2f0a1a358c2e385ad11de2344669800d08f631f430e86c9100613c40bf85f4801b14342a388d9113e171c46885ad1ac623bc0e980f300ce18743e088030ade05fc29685f5001a13c202ac033147e00040078a47000e241c76c809f16e6207c0dc868300aa284c517850d1b1901565b98409103e197c0548a37205606e449a80030d06098c03989f7145e1434136812505ca4bc43f992d700a900b61528d18805700ac0168be680670004019808114ae2b5c19681d322aa35ec7aa905f27da271a040c00f013e00cc1d380010d061c640e98f551b4e02040508a2d1fe225a452f824b08f60cb41ba88b5119206d420d83a9011e362c70f870b029202ba050cda71eaa074c3cb9155103e19b4050832d0a1a2d8c58b40a19272285423d88b5016d02066d38f5503a6000c3678263019625a452f84d7065a39a40408a11017e028455540bf8bb204f405f4081865a11ec38c8111010102fe2cc82630d9e0474072840912d2297c26d84e1065a22344358375017e093c1118bce8197098c6d38f550e32074c1d386cf0d061e5c5b99155103e197c33680f91272276c086847b16e223e40f585d911ea1d742af80cb0d72135488981bc81f33d5407c410d8e3224e44fc89db049a0bac04086c910c503962e881eb073a2bc44f34033813e00040078683000e19cc086895914ae2b5c0198a250432417c6c793ed004e10240548aa3205603044e383b9098214cc8af875d25d613fc8a683bd05960efa019c10d14ae0cb456b895900060004007868304c6048c05d8a0900662a8c07283d507a605c420b841520560304424887f07724fc402a81310e62014a091c09f000601cc007410d801e19cc04f83a700021a0c38c8f55021a048c4b48a2d14be3fc4125832d24f2363c08481b508120ea40548c7d1d761c2c55586c9095640ac06085cf08b221fc2ec85cb1a76036450841238e320e9c341879716e6207c20480a3024604ba051cb730e321e5c40f81b91eaa40ac86a80a3065a10545b1826d120203ca097c1b9260e293c475841504d9048e33980a8821b00047aa8719001e027c00186cf04c604344b48a5f065a363c03980bb14222aac8c1902b0182136c088943e821b098c7aa83a70d061e5c5b9881f00e602ec0de902b21aa028c07cc32d16c603ca051c939014603067aa902b21aa11ea051c1b9116a23d41fb8418813f027c0518a46813f0004007809f000a3d545b28a6d142e03046d381d308f63404524824b24f230e453a81b51836342a05bc7190f2e2dcc40f866d083223e412480b71c3e131438540c1800a29b438c8a170d0629d43cb8b73103e06e4524824b20be35b204fc00104c6027c0608d0103a635ec0028f5516ca292453a80f38e321e5c82f8054813f098c000800f0d06030468080070e3235ec0028f5516ca292453a905f055e4fb43cb826d013e0152060c00514d9013e67783ab00310006003804f14162b4452080011bce289c390895d01822a940728ecf15ba2964196824b1f9e143461c88eb0b8e042c41b89788183001c0278a0b15a229040008de7144e1c84001895d001e02ec52c832d049608647348c39021a042c56e8c1b0a1a25e42d689a50fe6232c55b9340817718cc4bd8234809f04740038ad1148200046f38a270e42000c079895d001e) (ReplayFast.packedGroup 6 0x1a0c003805d12b229b455180d11a3e036c4b789ec81a329b452b840f066a4724030cffd173e043202ec01d0d06001c36187131dfe02945ee8ea105ca0344113813100ba0c6c207825480bb1a0c3898bdd014a089c02e875d0ce63a8477f80c101e6016409c813d0e8a03840d284390e261b0c5268483184e285410a872300c23fda09ec001105a0e5c19381bf0166474c063413993f204e41278b308263293c6d68335114d034600286c30e2603745ee801d000e0c545328a4916a2049c06887ff100218ac4d44127800a251c318894281a30004002875d0e261b0c34180c114c6120c61380f313f601640918a1701a20c9c0df81270db1048e10a872311ba3fda079c0010ce620b40f583990bb202cc35d40c1800219cc41685d70b0a0a1407186bf018e110c059401d800a001c00e8ac7159e2aec535895514aa2a848ef915d1a6227746558335166238fc40183ad124e09da00ec007003a2b5c555801b158a25a453a8a5f0d861c4c3d88f6f0eaa0cd406e806d08b2069c3fc89150f96201200ec007003a29b455e8a571546347c3108f6f1a621d542cf83350181007600386c30e26247c75080dd05ca0074079805114a630f419a810d926609b206dc58d0c2e250ca2080db0d2503363618713267e1ffc30b805c818f1d7426e87ec80c31aac46c405d8e261b0c06e87ff100244cc1e88b5508fa11642cd8d36803b001418a8a6d14ca29a410b8a6b0f623a848788cab10060e3c9438546800f01840038155019204ac07581bb03fa32d2003c0612276001c2e88bdd00ba2b5c52f8a75159e28b457780f9066a1b0c12589b7164e069c1bc8c7d0ff210342a18463018e26942d6801d0ca501760308007021a033400089ab0f2a36ec32f85d1209618cc2da805d094e3a34283826504260c441168c98821b018489d8bdd000e048c086896f0152037c52b91c9066a2bfc335812f9ffa080a086c001024644ec18a8a6d142e29ac0868a490f6223f47508c1b049626dc0d2828513f626941c38a62824700042e886330ce616e42da805d094e3a34283860304ca084c90b822d05463c72066c0cd14c1043600085d120960c544168cff09ba03840ea874480c3001c0308155025604543618713019207dc341915d05ca06ec19a8daf166224cc3fc824f0295028e00082330452444c2a7408780020c9c47e83970ba23b0c28b8bdb0b0619142fd8cf103c62ff48fd8b0900fd018600080070ba2028c030904b010e4c740ab807b013a03343518ad6819b2504540822714fd021e00385d1019a2b5c56780f915ba021c54440f999621d7c3058816810f021c00040cd97ba001c2e880a300c225bc06680df8152089c60d8a551cf60cd42078b31094a39a421e40cd800217448258a8123922b441cb882d0cbe2f54a0940a380020c545368a6b14c2021e47e8327010e16d430591130ffe0fbc3ae83570ee1021e0008713064e0e5c361847322661b843ae820f280a01fc746824305f625ac8e04061800e00042e886330b6a11cc923867300c22b5c56791330ebe017456e80871d19018600085d10c6616d4923867300ba129c746809d010e46aa003c009000e44ec5ee806101462b5c52f8ac5159e28b457786c3066a1d547b789b718fa2c9c23d8543131d028e89d8bdd01462b1c5118e4114a9028e68f8091157a295c8e487551ede34b419a8ffd0cce2c5a048cd1f00a228847208a5280c3000489d8bdd062a29b45248a75142e29a453587b10a1a26dc3aa8d31195627642a3862711b2200c1e381850312298487d89fb156a0e32004c1f702aa0324095811502a606ec0fe87130d860cd42868b8910422e7c6968b311c7e024427284a5087a227443d87a911623c4c37040078146001c06f8009019a1c4c4ac806115ad00260048acf15763f9452a400997ba00241e783d101e62b5c52f801b158a1b0c19a87b10eaa069c3fc84d709b623bc48987ca81e7089c2fc8abc81cb18ec40540df8002027403d863b09fe00ac253801505fe170419140c19ffa271a05fc00101fe468c31f863b143d028e18a8a6114da24f45248a7514d229ac361871301ba0b9469889d902f2189c40183c719fe0514000839706c2027427f8f28813f00145678abb011f184460f406192de089c0308abc805718ec29340099006184430e8abd12a22b141038aba800f2a044a08a7f14c22a2453e87131a3e0142002c33f0001000e68c8602800300045428001151200ac34180bf0182000c004800115d62a045258a79000a023c0514003805617440008aeb018202fc001802b000e07d45418a4b1ef2207c04f865f0c6635d4711805c805700ac060c001005100ae003801b00022bac05f8a831eaa00ac7288a7d1b5219a4019905f149502fe0008a32801300040038a828003002400040958c6a025205ac7e1009d02563be83a08003001c0008ad915a6025405f8aa7043a02d452180c101b3032c06c86910cb1036606580c387be2bda060cae10f2e25840d88a5b018619ac336884f0181032e3398d19094e06aa060c0c10b8d030e6418ae0817f0004003821d15a602d457085d1012a04f4065800715b21e5c05f80c32225032e003800115b22b4c05a821d0ba2025409e8ae10f2e279c061c82108122bda05fc5d11f8e3bcc5ad916b0786464c152910a812b000404a40b5800e000405a91ff15c2)) (q (ReplayFast.packedGroup 6 0x2b1452f824b01be02cc5088a9b03962adc02682b90ac22692030c49f00f61df40ab8001193642da028ca531272023a025c001093e125c375810c8007012c00380030e1e018402892d52452356430b80b915fe2cc43ff87b30dfa2b42028c00100c2000c02580071242018c050805080c3000c387804b000e01ac96a922901521a0c03080d10e322962054c0011ab226143108803250e0f1c5ac859f21ee35cc046c2a7144d01ae00080030e1e012c003892100c601ac08480010ee62e9490186f1092203b411880f50b0d01ae71f8f730e42295a031c13f15261cdc5124003809601ac00180a9011a0abc33580b9066a2bfc7fe8e3f03223cf42a385ad00c6042c2c689bf02fa080a05cc93912de2962046c001000601ac02580071242023405c8f690c2e251c84f858d079e1ec4367923110b2168a05ccaa31b5a25da050c739050a02f2046c7b1015204740c8893913da293a028c001124201446bc80a080a302a42a6819114a5000e000806b0096001c02886830ce6018404682af01a224e452c8a4f22ba1e5c5b98f5f205626fc7b4847b0e86214429982e5218e1f0436486cb0eba0c242e592eb0a0e13fc05c916f17f638e432b8002811b000402580510d060184339806b000e248409980d1142a29348ae80f313f21dcc011808d22de01dc31c8149221e180c28389b0811b00045e4811900fa3a1c23984a115e6275c3ca84dd095e207c0d2826c80a30004035800700a20abc32f84a901f6023403c807707e205240a6875d21ee015c06a814b1c4105363ff90f103f607020a4c00104622fec93681050c05035600080790fb601dc88785070a0a03d44d8923501aa17142e68fcd241502367e2808d0046179408f86cc811b00047e2814509364bfc0464145800201f408f89f31d0e180c26884d9251103ee00081d70732012409c807707e203ec0f291bd0f8904e609781199f8a008a046c07b1f8a13fc887405180961ec40468001023201ac003804b12421ec48ae8051028a04e40a48773004601dc0a592ff0dee443c107850701ea26c406a81091c7e3dcc9688a5313764a1c2cf82bd0ffd052e91e89250941052600085e51792008c8b7807d023e08e49668c070d990516000811900d6001c1cc81318ee6469c011c00100f613fc17f910f180e008c97f8c150c0104be000916f0f8d046602587b10232023655e91c914ae34b40464119800201ac003804b009248c439c915d240603b4000873912421dcc5d286f11e5211cc248820f04624f5c28280b901ea26c406a8109023238fc7b9801909ba4b445298a4f232a0c7c18392870b3e168c14985c70fe61fdc2c7883708820812076c00113e601f2035c001000e01ac07685d12096442c03d812500ba000404a813080bb000424e8d5b00ba22a2092c0010ba2412c885807b07de08e44168bc9064a506c16c82fb246a0a6c5ec86ed168616cc5fe940f22a103b6076845f055d048e0008d5b0a5e3102076c001000e037c0258921246202860478a5323e22cc2047c005011d01ae00380df009602cc11a806b246228245498abd01422b447af8fa9201a09f441c40a18096001c06f80b3046a01ac55e8d2d0f62472452b808d8cce0cd40978afe80d7001c05980df0b32012c3679231011a025409c805100d627740fd406b80d62afa04acbe50001023600080df016648c42cc86cf0f62248409c805100d60184529406b800a45747b78d2d1956171c2a3887710ce222444b8d7d113e02340268f3901da091c04a806b079e122c3458802812b00141128f9a811b3dcc50a81af066a103c59883b31eba0a5a028ca1b1c822932025c0070096000453687210e32285c4908a6e809724f40288a650096185c4a3909f0b1a0b0c09385190b45012e000800700a202343418a6d014229bc3cb8b73103e06e404a8a6314921434136812511d62ab47c487c10486285c025830919f502560008683012a29248b7850d21ee09b44808a16814300040468a6d0f6224840998a1714c603cc4fd8a49009a143412580a1019b3ce44758b1a811b0014532893d14da29a410b90f110064a1c161808d14de40ac4d48189030a169463386950fe615b40d6408d800a29b465587b1071e151c2868a4880a3000449e8a6d000e033453485d12096442c1588a49011a306c028812314de0abc3cb866d001a098c098c74721d5048e000807b07de08e45e48325283638e4086c099246901460288000811b174406f8d7501190336002893d011e00045368cab01be27ec0598a63019a2dcc410882314de1e8c33489210a8e285c44f804d1492092c79c40cd81be27ec49e8a6d019a29bc2b68c8300ca036c7198669009a235401940df80020e642ea8b9081b71e5c66940cd800229b465587b11242285c0268a490142387c060c24b163d02ce000849d1ab622a4072805d998a2f62028c49d1d0d007605980008013000431d84ff17824f0a003c007003a29fc003801d1512001c00e8a81000e0074530871317ba347c06f805100c2292a003c00702aa03240958115001205ac0dd86c30d060cd43fc858d00c1007600e868300ba2b1c5678a6b12aa295406f8061881e0cd40308dae80bb0074341800700ba2b5c555896914ea297c3618713019a0cd43af876915ba2d443fc858d0ce603040798a9b1be2284402c8c27027a048c516405d803a) (q (ReplayFast.packedGroup 6 0x32443687870052053c8b187b114c225045408a7f14f2292c38986c3066a27b43fc859b0eba02a20a7c8070001032601480c9029e00040018b8310d9053e53c800322c629844a08a8114fe29f4525862110464a1c333811a8193000c3c380c910d905263a88753033213fc282935b236104f69898a808193084400040878006021c064811783260e2c0dd40c98002021c09580c902aa000c1bf81bb03fa0e240758921022a054408e812b03ee054c6558b89104619a405f811b02d504462d08000812f28241c58a56810f0004088882d00060dfc0438dd5068a01242ec81eb00b6053c08b8301063e1154229916f0812230c7d94087800204443d8800306fe248409e81511c3a017c03f858d0c2e021c0a485a3005e001c1c5821f14ae081c52a4087905a4f14a028795103e208432f840914ce4c5203fca4f0716280202fc00102a20c9c41685d12096028c043807f2412025c0f1805f0139054600085d903d64f9c66a8197039a10a48b785830a223eca09ec11100060dfc339819702a2016409e8001022201640df882d0ffe200430583c70d7a145c0f18429060a0a220cbc00119823352098c9fb07162922088c0030222375408e834502c61534098416394420e245294131800204440018dd500920dfc06f813102c506468d38000826300040018dd506fe04c20b1c0010222000c6ea804900c6058c5ee8191157a2aec0488ac48323000408880031baa01240318bdd0e8a0dfc06f811d02c63dbc0d0819f0cbe05d43ca819d220613fc03e8cff064a09fa0bace7b0322208206fc00100b6037c2ea908b1c4a440c1a6863b1d1a01f426e8996822300040b187b1000624840cb811d0092044498e8bdd043e27b40ba81a11b5a2bb20cbce1d032e068e529838b1409065e7b78d2d03460e2c52b8939032e29520d1cd2d1ede28244968a07032f32ac27b4111800200140cb892104c6058c08e8049263a2f740888abd153e2aec57e8ac5151e294c61e86c305ca02947b4811b015a2c6420781b7049e0df2088c00102c6065c08e892100924c747b781a1033e197c001837f034608a41b083c707e233fc08841a38002068c3008eef045633fc88741a3800213fc28380f116d906860028bdd15ae2b3c17a8a5f1be22aac36180dd16a216ac99f8554833b18240ce8600833f26246d78278833b06546e0419780060dfc00441918cce26b2004c0011bae027467f800882fb1ce46a841758002175404e908b0a5638920b8c57b0f561faa0b1c001000a1ec40018a6d127a29d4534897d149224841c593e514d627ec3618cab0a1a153417e80bf1a62299410b828b0a8e0e3a099c1eb0ce6176409986b91bf61812088c803042e09e457f840f066a1e5470a410b82162d5c088415b80024bfc37786f71d0e444c2de85b501322f641ae835f09fa316c41e415980023a1c5ec810f0b79055e00288030c6216aa0a6cfa904f9042e4a4810a8293298c5328f3b14d504fe5b78f268087185c021413380020e642ec81eb1f320352091c65f21b904663af81c080eb417c03a410b9556042c53241118036023c534896f157d043600086030c0204140b184ff143d042e4b78aa481f7086c4d440ed8c2e1d9c3ff405d98d2048c02e40e7800203fc20840d192ba27b455240bda056049a055c0ab157d01ae0248000800f27b45004003800e000c014400780062a24003806b000629844a0896f1505001e0018a810002000c955800714c2292c19a927917062862035c06b00063e0a035c003151201ac0018a8080d701ac00192ab000e1dcc054c6730d0626ac6dd8b9f0f2a1e8c2bb87530ea209b427f8505034a00648a9829f1a32083403e406b80062a24001800700d607448ec89ab0eba1e5405484cb0ea502ee5c180008153000c003806b03a226ac3ca91d90eba1ce40cc80011706001a035c00100d618cc92380bb000d01ae0018a8900064aac0e88007033a208202acc5902a500c60b5812b003e054a001c00302560554018815d03fa2dca018c001000604ac0648155000e24841334003800e000c56b896914ea01ac0188add03a63d7c0548aab0c2e16344df8f691842135c52f83351cd21fe407386cb02b2015429e8e9e8153006c04a80618002174482590eb00c201743a34031800201ac0018a7515ae001c36787b1124228b40188aab0c2e297c0548a2d14be092c555858d01422a6c02d85a3203a1dcc23986f70212083c06a8ced142100c6001800700d629d40008ad7124228b452f824b066a1ec406f812500ae00c493c840b081a034480e406b80d6000c53a8ad715ba001c05e8aab1ed225a47af902b09ae11ec4df8a5f066a1b3c0768a9b01f628b45568ba881f7006c33980f50c6a129a07ac00122de43da076c00111821c644b484bf0092284408888050ff21b2424493dd0ca502f6000801b1aea18cc923823480d700040018a7515ae001c36787b1124228b452f806b015228b412583350e421ec44b481331536016c593901d0816103408480d5142202f467640d5800207ac1cc85d9029d034654d8ad7145a297c125872112d228440e580bd956e042c02682b9134a14a42a1853b099902a655583350e4225a456282f524f2200c3ff840b081a0f441e78afb0a2a146434685a30a8a3b12035c00112421ec40928ad7145a297c19a92790816103456b8a2d0e42) (ReplayFast.packedGroup 6 0x25602280748127011453c4023823a29e42c6802281230114014404f800208fc0908d19002b005402784ff16cd01e6339860080eb000c024806b8002048403540498006048402483c30fc20efc2048ba1084e208430481c90f2a141c3a68199013501ae156916b20ee1ddc01b4065a3be1c4c09d40498002000c1e3907710061ddc3058176808b00041cc800307ba01141b180d7267a41e459d80f125ba01940b5812b00ea012414681eb00d501d6000806500064b740b5839907ba0d8c06b8087014a0a32032c0010732000c1ee804506c6035c99e9079167603c496e8097009201940f58943155601ae000807900060f741b08fc520da2fd48c0879519b1019600080970092000c1ee92dd0732047400d80430a9a024a024c0010732000c1ee804506c62cec0789079009207ac31a8cef06921acc2b88018809300041cc800307ba01141b18b3b01e241e499e807b03ae1f1486581df0d310116000800325ba0e640228065022a05ac03a858d00d607ac024805b02522fb406b8d4880d7000403a800300d6019409592dd02d605741d3815302e606ea03ac00100064b74035804500ca05ac08a80eb18320e641ee807503d60124094828301223ffc3974091825205740b587270d0607dc001860b012223c40c5895b0eba013c2ec8673094e0aac0c040918ec215a484b82f680eb0004001806b008a019409592dd02d6057408a80eb03ee0e641ee815303ae432c02481bb201a04a4698905f030e171c305836a80cb0004035804500064b7408e804900ca03440768005129228745558aa1012a04b2032c0050002011400180650d0601ac60c92dd074e01d406280b9159e2b24815809110061ffc4b6818921fe162a048c0050002000c96e806b008a019434180750c56182c05c8a5500922b3c564905f2056288c1c48a91183203140f5839907ba0e9c07780fb100226a41588f4700fa1e5427f8b3f012103ee3b38ac7193a2ab420b922e8173000403580451832000c032804925ba1a0c03a80c5017204e2062c13f12b902e660c80b90c5600141ad848300060e9c062875f10023a9c07d82d4818b0d6c5138a5915a2120c12586c31e6e34345a884ad116d01d660c894915562a8404a8aa5149e32c43af8801000a01d2032c00100d6011400192dd0092019406280fd0207001400183a712aa2aec8ef8ac921e215b4401902b028e1a5207ecc1904a22f7431080b8818b2a545488e0b196101960028003074e252450e8aa115162a7c1388aa50e6a1d7c3aa862713522002022c00100064b740de804500ca04a4035811507320f7407e80c5050e035c1b4820f04ad03f6000812b00060114094815d03ee098c1cc83dd023a054c19e810280cb0004035804500064b740de811d00ca0344076c6170b1a000c1d38cb10b462554548847f01da049a032c00300ca0316000839907ba4b0406540658002001400192dd008a01ac95d801b037a098c09c825117ba188487886a1250e200c12a80f50ebe019406240f5800a18842cf8003074e2b441c7850d0a8d02e640187ff0586000c1d387690906055a035c00100064b741cc83dd012e045403580a502520c4c04340978002000c96e839907ba047404b80a583d620b48e6844f08420c0204bc7b1010e025c5ab8948812f27b40918aaa812308f41b04087800601fe00083dd01f901de6178000804f2a8c3898aa08047168c01789ec8007000c95580871da5000e0118003004e3752038c719230900fe50e83931401009e000802700e2008c043800306fe04744be8345009201dc03f80910002016c2ec8133007e18d40974095a28e2872048c077032e02e44b78389126101fe0cb834502c6067c033814c80ef29641c48a2680e700040f589f32016176401f848d1f8a498a013c0230006375400080730d0601c4011808700060c540238049068a065c12a82bb0712009a039c0230006375408e8071010e096400d80230006065c0b1819f00ce05d4122801b1832024474c40718046000c6ea800123461094712402384c6021c001809500e2046c96a80730046387404b807f055e01dc7b4915d128a116c3cb80db205624e4410847b137221443e040778262000a039c08700e5008e001802300e20dfc00085d9046e07ac07a877d0dee149429584950d720d9437682a919c501c6000809500461a0c131808700060c5412a810b008e011409c8073004f2ba45ee8f6900e2009c67b4071800a2ba45688ac72056120c3af8070804f001403b8aff1b5e103c7b4915d1d32009c36180a5036e317458c413985762a6a04ac023010e000c0a7809480ef185c2c6896f16522b22011c001010e006c001802303460dfc08b810b02360abc3318237033a01fc87881390eba01e403b814b0ded067604380030046025604a810a8237000439e91a8821709541c582f282070ba40aa40bf8cc6023c18b40238002021c05f802305323f12011c001010e011405f8be90036040c08582af0cbe08dc37b923d0ea2008c74a8609242e49aa05fc001010e011496a811d00360c541288255081e208c5c486670cd202fc0238bdd048a208408d8e988333508c000419781d60e240dd412393da03260478a9e815303ac1c98192810f021c9558a890002000c3c3886d06fe03242ec80a90e7608dc7d2909913ca0da45a1825303ce048c41140a98006)))) (q (q (ReplayFast.packedGroup 6 0x20b4021804f00461ffc401875d0586001c14285850bae137400c80c70d7e063c8bc8443019d001e01c804500921ec40118745005e001c070803f15562a845518a1d1516069460d804d286e2762024c02f129203245554043800601fc011860b0c2e010c308861b0c3a2524500803f15562a845518a1d105a038c03d8a8a808b01240018039012217440d18cff04ba02343058fc70b6a01148a082ad1ff203ec8fa40918006022402486e9011b00e400187ff10061d741e3906d23ea41bc0b1408983e604840a587e10786061c152810e80db07fc036407981fa06ac21081c2809300e40018bdd074e01fc04487ff10061d74036809f0ed205340bc808d0ba601e4024408d804637540458003074e1ffc04f8769029a0614046808f0d2a2bbc5088a9b098a50da046ca0502f62a3a045ca2d011e2882044c00300fe008c6ea85990c16184430d861d0092174c2e88a8f157628845628a05157a01ee4db804080db02c4036808a80f30cc403d85210a5641ec0df406d905a0772024c0030b6a16e40808cff008a370c15681ab09b901160f581e100fa0a940e34039808a02140228039009201ae0178a788093000c022806b00922a22017c617005e1ffa00bc13f064e005c0f48cff002501160018039037a011484f80538006013c6618186809f107c15581c0808b000c01c81bd008a00be2c6861700060e9c40185a3058600bc28c8126808b000c3ae804f007206f41318023074e01fc92482f304aa042c5ee80cb015602e402290b1201a32c4401876520be16b4081814d1096014ca1b404f81fa03b41908d9e808b02ac05c90b101ea200a01cc04f00061ffc305806d14fe000c02780450ffe182c400806d031a098c01c86110c36094410185d1129d00e640083c70c16000c0c387e105564e843ad81fb0bfe00e2036c1d5013a01b404c81eb0b6213f42e1847080cf1ffc3058088808b00f40278263000601144008a7f0ffe187430d86110c16080c23985b50ba229f201ec09d0eee00f2027c04f0ebe2b1c4aa87670f621d74131800304aa492474c8b73082e29fc033915518b20032036c16d03bd013e027806d249225740018a83011e03140d68149157e1744051406d97ba013c3ae803d1502000c0c0875d151229fc5258c1b0ed61b0c02c89d902f2187403e8803078e023c53e8209000617a41568099092613f45fa8c9f08e101663368417104500f60018181004603f4062832703aa02740ef803d1ff2124c27e847104c212ec25b86b300b2079c6b8828e809f1d74001804f1506019e07e80c503aa02740b681df0c7600f4383906d02de124c6de404f8006008c027818103e604840a5809d00fa0efc080863f03e101160c081f30242052c03e87e10305008e04880030046019c096806d012a01143ff860b10020f1c9cc85d90ce6039c03c860303ea1aec2918169036e01f40a180ef026501c6038808c80db047400180450046019c096875d01ce025406887650136200c1618a790b1a16a403640e78bb219cc0fa80e70c6a34640a581b701de1a7c0b991f5026e0a842e786f708d603c2073c6730bb201e43018cef0d761adc0b4851d0a92052c0db807d0032050c077829d033e0b6205cc11923bd024e31d863f02e603bc03e406d823a16940c4806d09ae235c4348b8701d1019e07380670086000c1d380810126200c2c682c30b4a168c2d481890a32062a033c067008a02e44b94067800604b405c825d032e01140118a8901ce394432f80ff0072182c40187ff0586024c53e80450046200c00183a700ce3de450c8a81150609a41208bad031503fe0228a4a8173039c0968003017207bc06b81e5036e0f1c0ba88010eba1bdc91e849520f603c2073c12d0046074407f80e703fa383c3a3863f0c161ffc3ae81a0825b0114011928e800b001409640ad800a02b2020c0050081080e00282d480032f6400040218042000201ec03d00010806635800083fb0ce400041fb99c600020f7d33d000107ae5c6800083cf145c00041e58aae00020f0c2130001077e232800083b7001435041d991fa00020eacb6b000107465f48000839f2cec00041cd9d0e00020e0d015000106fe1868000836f41e400041b5965a00020d9c921000106be4ca8000835b0bb400041ab856600020d4c9f30001069e87580008133026400040f181e200020d1d04b0001068685b8000813b0274000416d82da0002067c0cf0001067e1678000833b3bbc0004197a40200020c5c0051351060611f800082ef137c0004175a1f200020b9d2570001058e64c8000829f45bc000414d800a25b20a5d077000105266eb8000828f34bc000413f97020002080c101000103fe07f800082772c040004139800a0892099c367000104c61b1800081d30014074412f87ca0002091c3e7000103f61ee800081f70d7c00040ef84720002076c2330001035e11b8000818b0e5c00040b987360002052c3990001025e0e881211ff205242f48c070e9e182204ac0010bb203fc71289e7093e4c7a00acd190029008e0228029014a02543d880970046026e0228294812f000c04b809b100502960008045012a000c07f92470002444c1f291270521026e1e3802d824200b400a4097812e000a00ac0150001025e000860b002b048400a402d805a0f0a04ac04515120254022811d0a9a29f2011c0450045) (ReplayFast.packedGroup 6 0x542c68617000a1c3c0018b5d166a05ca00ac015000e001438780030352032a00ac007000a004c03880d7001e356496a89850c42200c87883c70eba04cc2d78d388027004c0038005002a018c002870f0046000c0d48773240605f40a5807d074a06d200ac0bb000d004e00280070006051c031807101fa1c3c02781a904ba1dcc901819702fa01f40da807902ca006409d842b02e1003e0078007000a1c3c0118003034e048c0808200801f001c002870f0006051c9148062800f003c00980070006001489d8ae9002e009c032807f0b1a16a45ce80810dae027a009c005022a1c4c0aa400f827a0012003c007000a4c7489d8ae90006060400782ad03f607148fa814b0932148420e400f8ba60014387800305ba003c0a5807d032a35143f083bf091e109c0e48198801f174c24c85810b7629ec04c4007800a44ec01e8ae8800b008c0038193025607dc002800302aa06ec08b800f06060c5c1748029082e051c075824b0482274c47583b50e15003e00380290f62008c0038193001e06ec0aa8005000603f40a380eb049603dc027807f006220b40698129156e0c2464480130d021372007c0070052001c002812b001e0c0c00a80550006051c07b825d02b600cc0cb804b035100560038005000603dc02781870056024c2d98158801f001c00281550006051c07581bb049603f401180f704ba31940cb802d0665001e00380230f0e001c00280230006051c6ea4007802a001c00d80050046000c006800f003e00ec555401f802a003c0fa800700360014011800300c2174401980d718d204bc74485510265003e00a800715ba000c002801b001a074c52f8ad712d20e9c0a38a2d00c2092c5558c37024d003606c80cb025e0a949d0904c800f0054017801f001a2a0c728866d004629e47bc8a4b13fa2504669905f000e003a006c02f002a007c5418e510cd619b433180051ef2292c53e8a811282334c006826300c1007e0178015000a000c1d38147006e00fc30b858d128e427c2d482c3017a007a01fcaa5154625245278f3d22aa2dcc82f8417007e16b201bc0050006051c017801500461664030805d0e8e48c404781a7011639f455f8a05151e05e466981d3008100be00a8005000600dc728865f007200bc2048ed2807313fc3be870720f6182427a8106806f005401b8599000a000c01183a7028e013c06c825d030e301c0cb860b045648c43ff88030eba0b0c01c902b029a055c0bc84730eda01f408384ff0c1100e655f8a59250e03d201bc04314f20014011800300720aac01b814b040241b40808fc4806f1df401b4043800600140118147009e03640c3860b246200e45528a4f1e7a2a7c82f900d250e16b4551803f943a293c0118a01260e274c6b1870b0d922c2c32940398006061c30587ff0eba001401180b30056024c83a8158805f052c1df83bd02d24d9200ac02f002a00140118003007200ee4a383c71f2e080201cc7731ff202ec0908011012e061c60386090a42052a019c5d103460dba017c0050ee602ec00a87b10046000c5448a81143227f453c8c65011229dc60d8a4b009a016428680c0802b005400187b100fe007e011923100060e9c30b858d128e27b43ff8b9d25ae14640a6401580460014918801f002a2a8c55580050006051c50e87b100fe023c60d8a9f01a62a2c0268a4f260e143402c8b1e802b001409280050ee6319401192310006051c07e87b100fe022c12e8197005e00540288a8f1c9e2af42868059009a0332017c1cb005b083c03b8132803f008c5088a01002a049450240158ee6000c0478068800f16340894005800a001c0144011802a04bc0164007800a05540088005022a0554361812b000e05ac0fb8003074e057418b830305d21c140dc85411762376416989da80230014095801f0021005e416804f01fa031400b401f800a001c001882d037605ac07e802d0b1a045436187f9066e008c0c981ed16a207dc60d850d00b2171c01d86970c16186423e80e3015a1c8c09440118f620014095800702d6054c00f8086800f00140148005022a0554361802f000e000c095830300221a0c187803903aa027432281ea805f00140038003022a055418186c3005e00cc01cc0eb13a606ea019c0fd0c6602d467781d5020e0d240278018805f000c07e802303ae0ba420481c10276350c228844f018a0b12008c00500a9001e0028029000a00f40758155000606ec12580230152001c09587b1022a064c0fb83a70a1a343447580590b5a151c465889f00da3ce40a9804d0cc62e2447f84b111de07e2003c089000500160038033000a00bc0234005800e2f74019803f0ba200145678ad701f22b72002c007006600e40118dd517ba00fc2e882550b320bcc0088ad1144a0014563401180b2306c286854709ce221c466801114462b2474c824b01b63aec057813919d9004627388cd0b8e1b0c77f806701ba289c4d28011049618746868387100612c40bf859308c217d201fc251017e006a019c007010a001c01c8043008e2f74001804f030e182c40187ff0eba00cc01f80ca8067008c3ff924905860bcc12890b103b6095407a8cb120be2c3c0198ac704824b5a021c007010a000c02780530056061c3ae863f00fa00fe06182a50869001e022800700d6001c03a8a88800f2f7400180fd0072011403f804902be)) (q (ReplayFast.packedGroup 5 0x160018005001600cc05b8ac0801b002c0018a5b15c2051c03740078016000c0048ad3000e0874000874703522b843cb800d001e036402781d7180e061c1958039023e066c0ca80830069003e0018edf001500360d3863f002a013c0c340078016000c004821d028e3b7a000c0090006001410e800d00020044553909f000a002c00180090002175c569821d0236003452d8ae10f2e1d743b38765001e013c00980571042001c204849b0afe00847a584e2800f002c003879720be306c41080590812171c0618dcb08f5004e07e80a5039e06dc43281ae802300245f8849d0bba056c0e68fc5222604042df400d8012000c569821d0002002c0018ae10f2e003400a40018016000c5698ae10f2e2b0462c800b0006002410e800115a62b843cb8013002a013c6038187007205140ca80110d22182200ac0031a39004e0018009043a2b8456980a5001e013c0db8c070071003e0019239001500060048003043a127407285d31152322c000400b8012000c56c400980062a14004800b001e004c00a882d0ee603f40af801709ba10840f187d50276114435e81610fa20b1c1944017905a013c0108c890d6610c4215857d0282067435e4015800603f4053401380062a14001800f00121dcc632800b15c204945608663191a1d440108eb90d6647b40a48140801f000c5428003001206cc5148a7115c22b4c00780a114b604d402d80030496103c00980d502123ac2007c007000a000c570800f001500460a583bf02d204140bb807c8017000c542807f000629c45708a5b15fe000c0048773036628a457087950ea213fc0018a7114b6103c09a8ad3002602940c8400980062a14004801b0022005400b800b00060014553858d0c2e0074565400b81fa059c02b85d7050a161407e882d009e057c07180190d7e002c25c81e900fa14ac9de401b8022005400b806c802b000c004801515a6000c00d8aa6803b000c5538b29152d006e001858d0e910056001801103b228345388ad315c2296c09a840f002a31545144015818a017a008c009000600140038ae1001f023c560400980120044001800915c229c452d8135001e28a40018ad30006103c079801398aa2832007c00f001220b4062801d02a219cc30184a7021a485c0a78130801f0094004c07f00062b4c5708a7114b600240018ac1154e103c6968cab10421e8c2a38003000a2b2c3aa8003000a001c5658f691a3e1162004c003026a296c5388ae115a60024514800f141a029408880de801f103c62a4009818a0022003c00312c100160d88003800e001400181550e321c840ae80bb01d5000e0038005001e004c0388d5901ae) (q (ReplayFast.packedGroup 1 0x6a452d8a290496016c38d8ae10f2e0014553800f270e03f45608011199a04ea008c011026201cc082401180062a5c1bf80a5141a041402690d10265) (ReplayFast.packedGroup 0 0xc54280090016000c10e800115a62a5c003800d0e8e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h107 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z4021,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1530,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z286 7),Z3471,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z993,(R (R Z4096 u32 32) u115 115),Z993,Z993⟩,Z1705,(R Z2432 u127 127)⟩,⟨⟨Z466,Z3774,Z466,Z466⟩,(R u71 Z1153 71),Z1889,Z2610⟩,⟨⟨(R u6 Z642 6),(R Z3949 u91 91),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,Z2049,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z4040,Z866,Z866⟩,Z1563,Z2341⟩,⟨⟨(R u71 Z312 71),Z3546,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,Z1741,Z2469⟩,⟨⟨Z529,Z3897,Z529,Z529⟩,Z1200,(R u70 Z1940 70),Z2656⟩,⟨⟨(R u70 Z679 70),(R Z3967 u115 115),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1424 u91 91) u124 124),Z2135,Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z4059,Z896,Z896⟩,Z1629,Z2363⟩,⟨⟨(R u1 Z377 1),Z3635,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),(R Z4144 u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2487⟩,⟨⟨Z564,(R Z3913 u32 32),Z564,Z564⟩,Z1270,(R u7 Z1976 7),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u71 Z721 71),(R Z3985 u91 91),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R u123 (R u107 Z2202 107) 123),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z950 u91 91) u115 115),(R Z4077 u32 32),(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u1 Z1653 1),Z2384⟩,⟨⟨Z433,Z3696,Z433,Z433⟩,⟨(R u7 Z1118 7),(R (R Z4166 u124 124) u127 127),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1846,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z609,(R Z3933 u124 124),Z609,Z609⟩,(R (R Z1317 u89 89) u122 122),Z2016,Z2765⟩,⟨⟨Z772,(R Z4003 u115 115),Z772,Z772⟩,Z1510,Z2264,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3198,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),(R Z4026 u115 115),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z294 7),Z3489,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,(R (R Z4101 u32 32) u127 127),Z999,Z999⟩,Z1716,Z2444⟩,⟨⟨Z474,Z3816,Z474,Z474⟩,Z1163,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),(R Z3953 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1384,Z2060,Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3305,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,(R Z4045 u124 124),Z873,Z873⟩,(R (R Z1586 u91 91) u127 127),Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3585,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1043 117),Z4121,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1745,Z2473⟩,⟨⟨Z539,Z3901,Z539,Z539⟩,Z1210,(R u70 Z1947 70),Z2660⟩,⟨⟨(R u7 Z691 7),(R Z3973 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1431,(R (R Z2142 u58 58) u170 170),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,(R Z4063 u91 91),Z905,Z905⟩,Z1633,Z2368⟩,⟨⟨(R u1 Z385 1),Z3644,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3917,Z575,Z575⟩,Z1280,(R u71 Z1988 71),(R u117 Z2729 117)⟩,⟨⟨(R u71 Z729 71),(R Z3989 u32 32),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R u107 Z2214 107),Z2888⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z963,Z4082,Z963,Z963⟩,(R Z1661 u161 161),Z2392⟩,⟨⟨Z442,Z3706,Z442,Z442⟩,(R u7 Z1126 7),Z1850,Z2580⟩,⟨⟨Z616,(R Z3937 u127 127),Z616,Z616⟩,(R Z1321 u122 122),Z2023,Z2770⟩,⟨⟨Z781,(R Z4009 u124 124),Z781,Z781⟩,Z1514,Z2277,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3205 u122 122) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z846,(R Z4031 u127 127),Z846,Z846⟩,Z1549,Z2332⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3501,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1722,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z500 u43 43),Z3823,(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1184 u32 32),(R u6 Z1918 6),Z2648⟩,⟨⟨(R u70 Z664 70),Z3957,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u57 Z2074 57),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3312 u124 124) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z4049,Z880,Z880⟩,Z1621,Z2354⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3603,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,(R Z4134 u115 115),Z1057,Z1057⟩,(R Z1768 u43 43),Z2478⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3905,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1225 57),Z1952,Z2664⟩,⟨⟨(R u7 Z700 7),(R Z3977 u127 127),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1453 u61 61) u157 157),Z2158,Z2859⟩⟩,⟨⟨⟨Z163,Z3375,Z163,Z163⟩,⟨Z916,(R Z4068 u91 91),Z916,Z916⟩,Z1637,Z2374⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),(R Z4154 u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2547⟩,⟨⟨Z579,Z3923,Z579,Z579⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1997 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z739,Z3993,Z739,Z739⟩,Z1491,(R u107 Z2250 107),Z2892⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),(R Z4087 u124 124),(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1687 u105 105) u113 113),(R Z2408 u43 43)⟩,⟨⟨Z450,Z3749,Z450,Z450⟩,(R Z1132 u151 151),(R (R Z1875 u5 5) u53 53),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z625,Z3941,Z625,Z625⟩,Z1336,Z2034,(R Z2778 u53 53)⟩,⟨⟨Z790,(R Z4013 u127 127),Z790,Z790⟩,Z1519,(R (R Z2299 u61 61) u173 173),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3209 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,(R Z4035 u32 32),Z856,Z856⟩,(R Z1555 u32 32),Z2336⟩,⟨⟨(R u71 Z308 71),Z3521,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4111,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1730,Z2464⟩,⟨⟨(R u107 Z513 107),Z3866,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1191,(R u6 Z1924 6),Z2652⟩,⟨⟨(R u70 Z673 70),Z3963,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2117,Z2812⟩⟩,⟨⟨⟨Z88,Z3318,Z88,Z88⟩,⟨Z889,Z4054,Z889,Z889⟩,Z1625,Z2359⟩,⟨⟨Z368,Z3611,Z368,Z368⟩,⟨(R u6 Z1069 6),(R Z4139 u127 127),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1777 107),Z2483⟩,⟨⟨Z558,(R Z3909 u91 91),Z558,Z558⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z2685⟩,⟨⟨(R u7 Z706 7),Z3981,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R (R Z2166 u105 105) u122 122),Z2871⟩⟩,⟨⟨⟨Z189,Z3382,Z189,Z189⟩,⟨Z925,(R Z4073 u91 91),Z925,Z925⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨Z1105,(R Z4162 u124 124),Z1105,Z1105⟩,Z1839,Z2554⟩,⟨⟨Z599,(R Z3927 u115 115),Z599,Z599⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2003 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R Z760 u32 32),Z3999,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1505 u32 32),(R u107 Z2256 107),Z2897⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,(R Z4091 u32 32),Z988,Z988⟩,Z1698,(R u107 Z2413 107)⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,(R u71 Z1146 71),(R u117 Z1881 117),(R Z2593 u122 122)⟩,⟨⟨Z633,Z3945,Z633,Z633⟩,(R (R Z1346 u59 59) u155 155),Z2042,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z800 1),(R Z4017 u91 91),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2304,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z4023,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1531,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z287 7),Z3472,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,(R Z4098 u32 32),Z995,Z995⟩,Z1707,Z2435⟩,⟨⟨Z468,Z3810,Z468,Z468⟩,(R u71 Z1155 71),(R u117 Z1890 117),Z2613⟩,⟨⟨(R u6 Z644 6),(R Z3950 u91 91),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,Z2051,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4041,Z868,Z868⟩,(R (R Z1582 u91 91) u127 127),Z2342⟩,⟨⟨(R u71 Z313 71),Z3547,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1037 117),(R Z4117 u115 115),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1742,Z2470⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,Z1202,(R u70 Z1941 70),Z2657⟩,⟨⟨Z682,(R Z3968 u115 115),Z682,Z682⟩,(R (R Z1425 u91 91) u124 124),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3327,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,(R Z4060 u124 124),Z898,Z898⟩,Z1630,Z2365⟩,⟨⟨(R u1 Z379 1),Z3639,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4145,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1803,(R u57 Z2490 57)⟩,⟨⟨Z565,(R Z3914 u32 32),Z565,Z565⟩,Z1274,(R u7 Z1977 7),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u71 Z723 71),(R Z3986 u91 91),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),(R u123 (R u107 Z2204 107) 123),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4078,Z951,Z951⟩,(R u1 Z1655 1),Z2385⟩,⟨⟨Z434,Z3699,Z434,Z434⟩,⟨(R u7 Z1120 7),(R Z4167 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z610,(R Z3934 u124 124),Z610,Z610⟩,(R (R Z1318 u89 89) u122 122),Z2017,Z2766⟩,⟨⟨Z775,(R Z4004 u115 115),Z775,Z775⟩,Z1511,Z2267,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3199,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z4028,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,Z2329⟩,⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4102,Z1000,Z1000⟩,Z1718,Z2450⟩,⟨⟨Z477,Z3817,Z477,Z477⟩,Z1167,Z1905,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),(R Z3954 u32 32),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1385,Z2061,Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3306,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z4046,Z875,Z875⟩,Z1618,Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3598,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1045 117),(R Z4122 u127 127),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1746,Z2474⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3902,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1212,(R u70 Z1949 70),Z2661⟩,⟨⟨(R u7 Z694 7),(R Z3974 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u117 Z2835 117)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z907,(R (R Z4064 u32 32) u91 91),Z907,Z907⟩,Z1634,Z2369⟩,⟨⟨(R u1 Z386 1),Z3645,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),(R Z4150 u124 124),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3918,Z576,Z576⟩,Z1281,(R u71 Z1991 71),(R u117 Z2730 117)⟩,⟨⟨(R u71 Z730 71),(R Z3990 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R u123 (R u107 Z2215 107) 123),Z2889⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z965,Z4083,Z965,Z965⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z443,Z3742,Z443,Z443⟩,(R u7 Z1127 7),Z1851,Z2583⟩,⟨⟨Z618,(R Z3938 u127 127),Z618,Z618⟩,Z1327,Z2025,Z2771⟩,⟨⟨Z784,(R Z4010 u124 124),Z784,Z784⟩,Z1516,Z2280,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3206 u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z4032,Z847,Z847⟩,Z1550,Z2333⟩,⟨⟨(R u71 Z301 71),Z3505,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,(R Z4107 u115 115),Z1004,Z1004⟩,Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z501,Z3824,Z501,Z501⟩,(R Z1187 u32 32),(R u6 Z1920 6),Z2649⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u57 Z2081 57),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3313 u124 124) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,(R Z4050 u32 32),Z882,Z882⟩,Z1622,Z2356⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3606,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4136,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1769,Z2479⟩,⟨⟨Z554,Z3906,Z554,Z554⟩,(R u57 Z1226 57),Z1958,Z2665⟩,⟨⟨(R u7 Z701 7),(R Z3978 u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1454 u61 61) u157 157),Z2161,Z2860⟩⟩,⟨⟨⟨Z164,Z3376,Z164,Z164⟩,⟨Z919,(R Z4069 u91 91),Z919,Z919⟩,Z1638,Z2376⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),(R (R Z4155 u115 115) u124 124),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,Z2548⟩,⟨⟨Z580,Z3924,Z580,Z580⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1999 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z743,Z3994,Z743,Z743⟩,Z1499,(R u107 Z2251 107),Z2893⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),Z4088,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1693,(R u107 Z2409 107)⟩,⟨⟨Z451,Z3750,Z451,Z451⟩,(R u71 Z1139 71),(R (R Z1876 u5 5) u53 53),(R Z2590 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3942,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1339,Z2035,(R u117 Z2780 117)⟩,⟨⟨Z792,(R Z4014 u127 127),Z792,Z792⟩,Z1520,(R (R Z2300 u61 61) u173 173),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3210 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z4036,Z858,Z858⟩,(R Z1558 u32 32),Z2337⟩,⟨⟨(R u71 Z309 71),Z3522,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,(R Z4112 u127 127),Z1031,Z1031⟩,Z1731,Z2466⟩,⟨⟨(R Z521 u91 91),Z3868,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1194,(R u6 Z1925 6),Z2653⟩,⟨⟨(R u70 Z674 70),Z3964,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2122,Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z4055,Z892,Z892⟩,Z1626,Z2360⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4140,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1783 107),Z2484⟩,⟨⟨Z559,(R Z3910 u91 91),Z559,Z559⟩,(R u57 Z1234 57),(R u7 Z1968 7),Z2686⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R (R Z2167 u105 105) u122 122),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z190,Z3384,Z190,Z190⟩,⟨(R Z947 u115 115),(R (R Z4074 u91 91) u124 124),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z425,Z3690,Z425,Z425⟩,⟨Z1110,Z4163,Z1110,Z1110⟩,Z1841,Z2560⟩,⟨⟨(R Z601 u5 5),(R Z3928 u115 115),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u71 Z2004 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R Z763 u32 32),Z4000,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1507 u32 32),(R u107 Z2258 107),Z2898⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,(R Z4093 u32 32),Z989,Z989⟩,Z1699,(R u107 Z2415 107)⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,(R u71 Z1148 71),Z1883,Z2598⟩,⟨⟨(R u6 Z635 6),Z3946,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1347 u59 59) u155 155),Z2043,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z802 1),Z4018,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,Z2306,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z814 u145 145),Z4024,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1532,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z292 7),Z3473,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z996,(R (R Z4099 u32 32) u124 124),Z996,Z996⟩,Z1710,Z2437⟩,⟨⟨Z469,Z3811,Z469,Z469⟩,(R u71 Z1156 71),(R u117 Z1892 117),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3951,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1379,Z2054,Z2790⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,(R Z4042 u115 115),Z870,Z870⟩,(R (R Z1583 u91 91) u127 127),Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1039 117),Z4119,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1743,Z2471⟩,⟨⟨Z533,Z3899,Z533,Z533⟩,Z1204,(R u70 Z1944 70),Z2658⟩,⟨⟨Z686,Z3971,Z686,Z686⟩,(R (R Z1426 u91 91) u124 124),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z900,Z4061,Z900,Z900⟩,Z1631,Z2366⟩,⟨⟨(R u1 Z382 1),Z3641,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),(R Z4146 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1806,(R u57 Z2496 57)⟩,⟨⟨Z569,Z3915,Z569,Z569⟩,Z1275,(R u7 Z1978 7),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),(R u123 (R u107 Z2206 107) 123),Z2886⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3412,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4079,Z952,Z952⟩,(R u1 Z1656 1),Z2386⟩,⟨⟨Z437,Z3701,Z437,Z437⟩,(R u7 Z1122 7),Z1848,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z612,Z3935,Z612,Z612⟩,(R (R Z1319 u89 89) u122 122),Z2019,Z2767⟩,⟨⟨Z777,Z4007,Z777,Z777⟩,Z1512,(R Z2275 u124 124),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3200,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z4029 u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1546,Z2330⟩,⟨⟨(R u7 Z296 7),Z3495,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4104,Z1001,Z1001⟩,Z1720,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,Z1170,(R u6 Z1912 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3955,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R u57 Z2070 57),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3310,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,(R Z4047 u127 127),Z876,Z876⟩,Z1619,Z2351⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3599,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1048 117),Z4132,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1749,Z2475⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3903,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2662⟩,⟨⟨(R u7 Z695 7),Z3975,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1450 u61 61) u157 157),Z2154,(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z161,Z3372,Z161,Z161⟩,⟨Z911,(R Z4065 u91 91),Z911,Z911⟩,Z1635,Z2371⟩,⟨⟨(R Z391 u137 137),Z3651,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1824 u44 44) u164 164),(R Z2511 u53 53)⟩,⟨⟨Z577,Z3921,Z577,Z577⟩,Z1283,(R u71 Z1993 71),(R u117 Z2736 117)⟩,⟨⟨(R u71 Z732 71),Z3991,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R u123 (R u107 Z2216 107) 123),Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3422,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u148 148),(R Z4084 u115 115),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z446,Z3743,Z446,Z446⟩,(R u7 Z1129 7),Z1852,Z2586⟩,⟨⟨Z619,Z3939,Z619,Z619⟩,Z1333,Z2028,(R Z2776 u53 53)⟩,⟨⟨Z786,Z4011,Z786,Z786⟩,Z1517,Z2283,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3207 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,(R Z4033 u91 91),Z849,Z849⟩,Z1552,Z2334⟩,⟨⟨(R u71 Z302 71),Z3517,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1009,Z4109,Z1009,Z1009⟩,Z1725,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u107 Z504 107),Z3825,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1189 u32 32),(R u6 Z1921 6),Z2650⟩,⟨⟨(R u70 Z668 70),Z3961,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1400 u32 32),(R u57 Z2083 57),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3315 u124 124) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z4051,Z884,Z884⟩,Z1623,Z2357⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3608,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4137 u124 124),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1772 u43 43),Z2480⟩,⟨⟨Z555,Z3907,Z555,Z555⟩,(R u57 Z1229 57),(R u7 Z1962 7),Z2666⟩,⟨⟨(R u7 Z703 7),Z3979,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R (R Z2164 u105 105) u122 122),Z2862⟩⟩,⟨⟨⟨Z187,Z3378,Z187,Z187⟩,⟨Z921,(R Z4070 u91 91),Z921,Z921⟩,Z1639,Z2377⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),(R Z4156 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1831,Z2551⟩,⟨⟨Z590,Z3925,Z590,Z590⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2000 71),(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨Z746,Z3997,Z746,Z746⟩,Z1500,(R u107 Z2253 107),Z2895⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),(R Z4089 u127 127),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1695,Z2410⟩,⟨⟨Z453,Z3752,Z453,Z453⟩,(R u71 Z1142 71),Z1879,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3943,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1344 u59 59) u155 155),Z2038,(R u117 Z2781 117)⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,(R (R Z2301 u61 61) u173 173),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z4037,Z860,Z860⟩,(R Z1559 u32 32),Z2339⟩,⟨⟨(R u71 Z310 71),Z3524,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4114,Z1032,Z1032⟩,Z1733,Z2467⟩,⟨⟨Z527,Z3895,Z527,Z527⟩,Z1196,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u70 Z676 70),Z3965,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,Z2124,Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4056,Z894,Z894⟩,Z1627,Z2361⟩,⟨⟨(R u1 Z373 1),Z3632,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),(R Z4141 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1795 u115 115),Z2485⟩,⟨⟨Z560,Z3911,Z560,Z560⟩,(R u57 Z1235 57),(R u7 Z1973 7),Z2689⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2168 u105 105) u122 122),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z948 u91 91) u115 115),(R Z4075 u91 91),(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨Z428,Z3691,Z428,Z428⟩,⟨(R u7 Z1113 7),(R Z4164 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1842,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3931,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,Z2005,Z2753⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,Z1508,Z2260,Z2899⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,(R Z4094 u32 32),Z990,Z990⟩,Z1701,(R u107 Z2419 107)⟩,⟨⟨Z460,Z3767,Z460,Z460⟩,(R u71 Z1150 71),(R u117 Z1884 117),Z2601⟩,⟨⟨(R u6 Z638 6),Z3947,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1348 u59 59) u155 155),Z2045,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z804 1),(R Z4019 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,Z2311,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z4025,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z293 7),Z3488,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,(R Z4100 u32 32),Z998,Z998⟩,Z1715,Z2439⟩,⟨⟨Z472,Z3813,Z472,Z472⟩,Z1158,(R u117 Z1895 117),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3952,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,Z2059,Z2791⟩⟩,⟨⟨⟨Z35,Z3304,Z35,Z35⟩,⟨Z872,Z4044,Z872,Z872⟩,(R (R Z1585 u91 91) u127 127),Z2345⟩,⟨⟨Z315,Z3583,Z315,Z315⟩,⟨Z1041,(R Z4120 u124 124),Z1041,Z1041⟩,Z1744,Z2472⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,Z1207,(R u70 Z1946 70),Z2659⟩,⟨⟨(R u7 Z688 7),Z3972,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,(R Z4062 u127 127),Z902,Z902⟩,Z1632,Z2367⟩,⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),(R Z4147 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1812,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3916,Z574,Z574⟩,Z1277,(R Z1979 u167 167),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R u123 (R u107 Z2213 107) 123),Z2887⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4081,Z954,Z954⟩,(R u1 Z1659 1),Z2390⟩,⟨⟨Z440,Z3703,Z440,Z440⟩,(R u7 Z1124 7),Z1849,Z2579⟩,⟨⟨Z613,Z3936,Z613,Z613⟩,(R (R Z1320 u89 89) u122 122),Z2022,Z2768⟩,⟨⟨Z778,Z4008,Z778,Z778⟩,Z1513,Z2276,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3204,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z4030,Z845,Z845⟩,Z1547,Z2331⟩,⟨⟨(R u7 Z297 7),Z3500,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1721,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z496 u43 43),Z3820,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1176,(R u6 Z1915 6),Z2647⟩,⟨⟨(R u70 Z661 70),Z3956,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u57 Z2072 57),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3311 u124 124) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,(R Z4048 u91 91),Z878,Z878⟩,Z1620,Z2353⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2476⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3904,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2663⟩,⟨⟨(R u7 Z697 7),Z3976,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1451 u61 61) u157 157),Z2156,(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨Z162,Z3373,Z162,Z162⟩,⟨Z913,(R Z4066 u91 91),Z913,Z913⟩,Z1636,Z2372⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),(R Z4152 u127 127),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1825 u44 44) u164 164),Z2541⟩,⟨⟨Z578,Z3922,Z578,Z578⟩,Z1286,(R u71 Z1994 71),(R u117 Z2742 117)⟩,⟨⟨Z735,Z3992,Z735,Z735⟩,Z1490,(R u107 (R Z2218 u105 105) 107),Z2891⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z4086,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1679 65),(R Z2404 u43 43)⟩,⟨⟨Z448,Z3746,Z448,Z448⟩,(R u7 Z1130 7),Z1863,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,Z1334,Z2033,(R Z2777 u53 53)⟩,⟨⟨Z787,Z4012,Z787,Z787⟩,Z1518,(R (R Z2297 u61 61) u173 173),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3208 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z4034,Z854,Z854⟩,Z1553,Z2335⟩,⟨⟨(R u71 Z303 71),Z3519,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4110 u124 124),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1727,Z2463⟩,⟨⟨(R u107 Z507 107),Z3854,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1190,(R u6 Z1923 6),Z2651⟩,⟨⟨(R u70 Z670 70),Z3962,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R Z2086 u43 43),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3317,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z4052,Z886,Z886⟩,Z1624,Z2358⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3610,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4138,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1774 107),Z2482⟩,⟨⟨Z556,Z3908,Z556,Z556⟩,(R u57 Z1231 57),(R u7 Z1965 7),Z2667⟩,⟨⟨(R u7 Z704 7),Z3980,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R Z2165 u105 105),Z2863⟩⟩,⟨⟨⟨Z188,Z3380,Z188,Z188⟩,⟨Z924,(R (R Z4071 u91 91) u115 115),Z924,Z924⟩,Z1640,Z2378⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u70 Z1103 70),(R (R Z4157 u115 115) u127 127),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1837,Z2553⟩,⟨⟨Z596,Z3926,Z596,Z596⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2002 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z752,Z3998,Z752,Z752⟩,(R Z1502 u32 32),(R u107 Z2254 107),Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,(R Z4090 u32 32),Z986,Z986⟩,Z1696,Z2412⟩,⟨⟨Z454,Z3754,Z454,Z454⟩,(R u71 Z1144 71),Z1880,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3944,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1345 u59 59) u155 155),Z2040,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,(R (R Z2302 u61 61) u173 173),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z4039,Z863,Z863⟩,Z1562,Z2340⟩,⟨⟨(R u71 Z311 71),Z3545,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),Z4115,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1736,Z2468⟩,⟨⟨Z528,Z3896,Z528,Z528⟩,Z1198,(R u70 Z1938 70),Z2655⟩,⟨⟨(R u70 Z677 70),Z3966,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1423 u91 91) u124 124),Z2126,Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,(R Z4057 u115 115),Z895,Z895⟩,Z1628,Z2362⟩,⟨⟨(R u1 Z376 1),Z3633,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4143,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2486⟩,⟨⟨Z563,Z3912,Z563,Z563⟩,Z1269,(R u7 Z1974 7),Z2692⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2169 u122 122),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z949 u91 91) u115 115),(R (R Z4076 u91 91) u127 127),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z431,Z3694,Z431,Z431⟩,⟨(R u7 Z1116 7),(R Z4165 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1845,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z604 u5 5),Z3932,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1312,Z2011,Z2764⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,Z1509,Z2262,Z2901⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,(R Z4095 u32 32),Z992,Z992⟩,Z1704,(R u107 Z2421 107)⟩,⟨⟨Z463,Z3773,Z463,Z463⟩,(R u71 Z1152 71),(R u117 Z1886 117),Z2607⟩,⟨⟨(R u6 Z641 6),Z3948,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,Z2048,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z806 1),Z4020,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1529,Z2317,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
