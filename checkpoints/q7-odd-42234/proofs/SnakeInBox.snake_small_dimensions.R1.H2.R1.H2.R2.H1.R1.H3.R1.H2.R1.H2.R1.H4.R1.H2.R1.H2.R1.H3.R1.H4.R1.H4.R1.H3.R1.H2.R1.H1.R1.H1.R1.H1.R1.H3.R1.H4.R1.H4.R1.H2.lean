import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2466176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789224625) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 128653061865496) (lf 93469629776035) (lf 93469629776035)) (lf 4094074909) (lf 52233044189259)) (node (node (lf 253969) (lf 3178765) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 131956025983066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 1827037)) (node (node (lf 7822122132367603810436) (lf 3178833) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 981886983952621714) (lf 10200743943) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 16040845519) (lf 132507057873069))) (node (node (node (lf 873787397950718084) (lf 68726792364093) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 120960977551514)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 811075)) (node (node (lf 100615985504407) (lf 3342701) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 12684894365) (lf 15301640199) (lf 12684894365) (lf 12684894365)) (lf 8120639529) (lf 16174948553) (lf 9298240007368015970476))) (node (node (node (lf 1237127) (lf 2089199) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 125356540198966) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 16980353243)) (node (node (lf 3422740499) (lf 3309861) (lf 3422740499) (lf 3422740499)) (lf 11611234469) (lf 8412634141899923931268) (lf 130307766132933)) (node (node (lf 252219172996677640) (lf 10200743941) (lf 252219172996677640) (lf 252219172996677640)) (lf 29140480991253) (lf 7315497029) (lf 131407546245323)) (node (node (lf 3468267126628559306774) (lf 12080021521) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1116994424494424216) (lf 50583239802948) (lf 69826438324303))) (node (node (node (lf 368645) (lf 2040049) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (lf 1144019320927797406) (lf 6376087631)) (node (node (lf 46731190542357) (lf 3277107) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 1646665) (lf 57181181886502)) (node (node (lf 10404224882845128286226) (lf 15301640197) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 5302214727) (lf 59930565189677)) (node (node (lf 10805829785) (lf 16107044881) (lf 10805829785) (lf 10805829785)) (lf 104466222637226) (lf 6308905030) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 679987) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 139648178307096) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 52232909905995)) (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 128658162139236) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 1810649)) (node (node (lf 1237015) (lf 3178845) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 58829979639883) (lf 66528037642313)) (node (node (lf 6241361947) (lf 12080021511) (lf 6241361947) (lf 6241361947)) (lf 3825655849) (lf 62127843434569) (lf 139104127639757))) (node (node (node (lf 303109) (lf 68726725247036) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 4228341815) (lf 68725718605909)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (lf 1417261) (lf 97926681115943859833552900) (lf 1876069)) (node (node (lf 819742003801809030) (lf 3285391) (lf 819742003801809030) (lf 819742003801809030)) (lf 3959873587) (lf 981897982156300482) (lf 1117024664621220008)) (node (node (lf 8117414157133615939732) (lf 16107044871) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974297) (lf 5704933443) (lf 7584211051))) (node (node (node (lf 40134926082057) (lf 17114718399) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691307043) (lf 138550679928886) (lf 3691307043) (lf 3691307043)) (lf 96114251522628260181950494) (lf 121510733455517)) (node (node (lf 3025491222364862709779) (lf 3309863) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12685025453) (lf 1630279) (lf 129757943210180)) (node (node (lf 119309428007061) (lf 12080021509) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 15906480331) (lf 130857723322570)) (node (node (lf 10671579287) (lf 12482723857) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 50583239688212) (lf 110621361578709332567638062))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 57727649128487) (lf 136352864600136) (lf 57727649128487) (lf 57727649128487)) (lf 4094107697) (lf 69825364451359)) (node (node (lf 83418980732527781374738436) (lf 3309887) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 360328107062231048) (lf 7584161893)) (node (node (lf 87421711769747) (lf 16107044869) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 7449731143) (lf 62129722662989)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 14564368585) (lf 62129722499121)))) (node (node (node (node (lf 1335429) (lf 2089143) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 109962437656616) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 423388398255423514)) (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 139653278580836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 1777825)) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (lf 97318524526761) (lf 12175328519692063703115) (lf 136905372803301)) (node (node (lf 4093878293) (lf 12482723847) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 114912858317001) (lf 132507057823917))) (node (node (node (lf 1351813) (lf 16980353213) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (lf 4228309039) (lf 68725718556749)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (lf 7315234859) (lf 117111747289283) (lf 59930430971973)) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (lf 3959840787) (lf 5436448843) (lf 59930565173323)) (node (node (lf 4228128799) (lf 16912449543) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 679955) (lf 8523751535))) (node (node (node (lf 110512261243017) (lf 17114833137) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 119859250413626) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 16980353237)) (node (node (lf 84672462880915) (lf 3260715) (lf 84672462880915) (lf 84672462880915)) (lf 15906349229) (lf 5302198343) (lf 1062977070777794724)) (node (node (lf 7969822186296669536392) (lf 12482723845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 15906480325) (lf 130857655943338)) (node (node (lf 14966579351) (lf 14227767313) (lf 14966579351) (lf 14966579351)) (lf 2287666513556575436826) (lf 990910679573102740) (lf 140203907735759))) (node (node (node (lf 1679505) (lf 3260675) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 125358553464916) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 34088887386144) (lf 14967070927)) (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 128106595147973) (lf 8121098345)) (node (node (lf 120407060603027) (lf 16912449541) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913847318) (lf 14027448519) (lf 68726792429645)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 4094124061) (lf 119311307448473) (lf 508966138500743216)))) (node (node (node (node (lf 1597575) (lf 2039993) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 122060556427466)) (node (node (lf 1695879) (lf 3178773) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 55530505150531) (lf 7181475939)) (node (node (lf 3691241495) (lf 3178861) (lf 3691241495) (lf 3691241495)) (lf 797232803100295312) (lf 129206509478091) (lf 136904835899561)) (node (node (lf 10537361557) (lf 14227767303) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 16174948559) (lf 139104127590573))) (node (node (node (lf 188423) (lf 8523726942) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 102266795671606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341855) (lf 12839492372788972978204)) (node (node (lf 1812111379) (lf 3326241) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 125907840344261) (lf 486445941139456036)) (node (node (lf 31338296188949) (lf 139269) (lf 31338296188949) (lf 31338296188949)) (lf 31339638579237) (lf 5436448837) (lf 495455339820105770)) (node (node (lf 6375596059) (lf 10200743953) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 51132995625029) (lf 69826572574767))) (node (node (node (lf 237585) (lf 2089201) (lf 237585) (lf 237585)) (node (lf 819747502366670982) (lf 136351925076026) (lf 819747502366670982) (lf 819747502366670982)) (lf 860289795624386718) (lf 139103053717709)) (node (node (lf 29139004465171) (lf 3309873) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 113812943986883) (lf 7449665575)) (node (node (lf 50031738724379) (lf 14227767301) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524820) (lf 5436465227) (lf 62129722712141)) (node (node (lf 2214846489) (lf 15301640209) (lf 2214846489) (lf 2214846489)) (lf 270248416591036442) (lf 990910679573102740) (lf 1144046262788374734))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 17114587295)) (node (node (lf 117108525703317) (lf 3195211) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 8560262142083443769540) (lf 8121032745)) (node (node (lf 120409073901723) (lf 139271) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 14966972619) (lf 110016824868412175078228012)) (node (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 16711884953) (lf 16175177961))))) (node (node (node (node (node (lf 548869) (lf 8892402629997261095088) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (lf 8389107765) (lf 52233044189211)) (node (node (lf 385041) (lf 3195149) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 136354072559706) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 1827033)) (node (node (lf 7822230218758660702340) (lf 3211601) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3288719401) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 3825655861) (lf 8781650092566125297862) (lf 139104127639781))) (node (node (node (lf 1089541) (lf 8389492828) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 100067638165556) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 122060489179290)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 139654620758136) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 811043)) (node (node (lf 100615985488019) (lf 3162479) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 129206509461699) (lf 1117024664621449416)) (node (node (lf 12684861589) (lf 15301927012) (lf 12684861589) (lf 12684861589)) (lf 8120639513) (lf 8855378520966094717072) (lf 9298226494919463764140))) (node (node (node (lf 1368199) (lf 2089183) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 128655075131446) (lf 3154452519) (lf 3154452519)) (lf 69823216705567) (lf 14832853149)) (node (node (lf 5570224147) (lf 3162407) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 8412670170696942895236) (lf 130307766132901)) (node (node (lf 88520954929289) (lf 10201636888) (lf 88520954929289) (lf 88520954929289)) (lf 33538661720085) (lf 7315628109) (lf 131407546245291)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 50583239802900) (lf 69826438324271))) (node (node (node (lf 630789) (lf 139654890193136) (lf 630789) (lf 630789)) (node (lf 31338833174565) (lf 125357748158536) (lf 31338833174565) (lf 31338833174565)) (lf 4228358193) (lf 8523604059)) (node (node (lf 46732801155093) (lf 3309875) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 44535120453701) (lf 60480119423014)) (node (node (lf 10404368998033204142098) (lf 15301910628) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680295) (lf 6375989323) (lf 68726792478797)) (node (node (lf 10805813401) (lf 16107315312) (lf 10805813401) (lf 10805813401)) (lf 104466222637210) (lf 6308904982) (lf 62129856946257)))) (node (node (node (node (lf 548899) (lf 6577340466) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 98967321215016) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 423388948615282762)) (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 1810641)) (node (node (lf 30238247673875) (lf 3195229) (lf 30238247673875) (lf 30238247673875)) (lf 7583703085) (lf 58829979607107) (lf 66528037642281)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 62127843418185) (lf 139104127639725))) (node (node (node (lf 565253) (lf 68726725247036) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 119858847760436) (lf 99517413531813) (lf 99517413531813)) (lf 4228341807) (lf 51133398294557)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (lf 3288703019) (lf 112713432342723) (lf 59930162520133)) (node (node (lf 819742003734659206) (lf 3309935) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691405347) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 1302559) (lf 16107233392) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 5704933395) (lf 69826572574827))) (node (node (node (lf 79790579942186610048679940) (lf 17114587327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691372583) (lf 139650191573046) (lf 3691372583) (lf 3691372583)) (lf 105015911309487) (lf 139103053766861)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 4899528771) (lf 129757943210148)) (node (node (lf 6789122479188201341064) (lf 12080685108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 14027432133) (lf 130857723322538)) (node (node (lf 12819095707) (lf 12483436602) (lf 12819095707) (lf 12819095707)) (lf 33539064487963) (lf 119311307415701) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786647049) (lf 138551887888456) (lf 26940786647049) (lf 26940786647049)) (lf 4094042145) (lf 8523604047)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702699) (lf 468414498119122952) (lf 8121032805)) (node (node (lf 102815008792731) (lf 16107217008) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 7449862223) (lf 62129722662957)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 16711885013) (lf 508967238281003088)))) (node (node (node (node (lf 1597573) (lf 17047683254) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 122610379350219)) (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 131957099724906) (lf 102816082665643) (lf 102816082665643)) (lf 46734143692867) (lf 1712289)) (node (node (lf 3691192343) (lf 3162463) (lf 3691192343) (lf 3691192343)) (lf 132503030849709) (lf 12175328519692063694914) (lf 132506789388489)) (node (node (lf 6241361941) (lf 12483354682) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 14027448525) (lf 139104396091597))) (node (node (node (lf 1613957) (lf 139104060407996) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228309023) (lf 68725718556701)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (lf 3288703013) (lf 125907840311491) (lf 57731139018789)) (node (node (lf 18143619768329) (lf 57349) (lf 18143619768329) (lf 18143619768329)) (lf 92484965266054652776169490) (lf 5167996997) (lf 59930565173291)) (node (node (lf 6375612447) (lf 16912539772) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 6107586627) (lf 7584211023))) (node (node (node (lf 6198790635083801870468) (lf 2089213) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 125356808634426) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 14832803997)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 598087) (lf 7449944135)) (node (node (lf 7969822190145161576584) (lf 12483338298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 15906611405) (lf 1941613)) (node (node (lf 14966841503) (lf 14228267092) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 120960776315028) (lf 140203907735727))) (node (node (node (lf 1286277) (lf 3293443) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 128657088397396) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34088618950688) (lf 17114587355)) (node (node (lf 117108525670547) (lf 3293509) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 128107132035269) (lf 7584161865)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 12819308727) (lf 14966989007) (lf 68726792429613)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 8389107771) (lf 136903762026649) (lf 16175194345)))) (node (node (node (node (lf 1335443) (lf 16712016089) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 131952670539816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 136355548954736) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 6778806339)) (node (node (lf 84022336846697872777953286) (lf 3195245) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1080961229026328720) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 14027432137) (lf 9298240007368016167116))) (node (node (node (lf 319495) (lf 8523726910) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 12839492372788570325020)) (node (node (lf 3422724115) (lf 3178789) (lf 3422724115) (lf 3422724115)) (lf 7315234853) (lf 125908377215173) (lf 468429893160960036)) (node (node (lf 252219172996694036) (lf 1187845) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339638579221) (lf 6241787981) (lf 495455339819909162)) (node (node (lf 4228112407) (lf 10201735192) (lf 4228112407) (lf 4228112407)) (lf 1116994424628740264) (lf 51132995624981) (lf 8523735147))) (node (node (node (lf 368657) (lf 16980582641) (lf 368657) (lf 368657)) (node (lf 819750800968704134) (lf 138550948364346) (lf 819750800968704134) (lf 819750800968704134)) (lf 1144019321196298414) (lf 139103053717661)) (node (node (lf 46731190509587) (lf 3162419) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 109964519030918) (lf 60480119652422)) (node (node (lf 32437673615379) (lf 14228168788) (lf 32437673615379) (lf 32437673615379)) (lf 101167217803412) (lf 5436465223) (lf 62129722712109)) (node (node (lf 2214830105) (lf 15302008932) (lf 2214830105) (lf 2214830105)) (lf 105016045559963) (lf 6376022087) (lf 1144046262788374702))) (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 7969930299079227113608) (lf 7047028777)) (node (node (lf 120409073868947) (lf 1187847) (lf 120409073868947) (lf 120409073868947)) (lf 12819292327) (lf 16040714443) (lf 132507057873125)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 136903761928345) (lf 16175177905))))) (node (node (node (node (node (lf 286727) (lf 811091) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 136349643374616) (lf 29139809902627) (lf 29139809902627)) (lf 8389107757) (lf 51133398278171)) (node (node (lf 647185) (lf 3244301) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 138553095848026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 1827025)) (node (node (lf 7822230220957683957892) (lf 3244369) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7583703087) (lf 1663051) (lf 66527500738601)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 1712209) (lf 130307900350669))) (node (node (node (lf 73733) (lf 8389492796) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 1810525)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 7181459523)) (node (node (lf 711652314142883974) (lf 3211631) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 129207314800843) (lf 1117024664621449384)) (node (node (lf 14832345237) (lf 15704342535) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 696403) (lf 9298240007367613317292))) (node (node (node (lf 1630343) (lf 2089151) (lf 1630343) (lf 1630343)) (node (lf 3691323431) (lf 131953610063926) (lf 3691323431) (lf 3691323431)) (lf 69823216672815) (lf 121510733455565)) (node (node (lf 3422773267) (lf 3211559) (lf 3422773267) (lf 3422773267)) (lf 15906218155) (lf 8412670172895966150788) (lf 128108474179749)) (node (node (lf 88520954912905) (lf 11274616837) (lf 88520954912905) (lf 88520954912905)) (lf 270246767524986916) (lf 3984911095072614334532) (lf 130307900137643)) (node (node (lf 10805829783) (lf 12214255633) (lf 10805829783) (lf 10805829783)) (lf 34638710399027) (lf 46734747664404) (lf 8523735119))) (node (node (node (lf 368669) (lf 3162371) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 128656283091016) (lf 22542605918217) (lf 22542605918217)) (lf 4228358177) (lf 6376087583)) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 44535120437257) (lf 60479716769830)) (node (node (lf 10404369013426501156891) (lf 15704342533) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680279) (lf 7449731147) (lf 68726792478765)) (node (node (lf 725166411895472272) (lf 16643981329) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 5503500310) (lf 62129856946225)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089209) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 100066832859176) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 423388948615282714)) (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 13624729795) (lf 1810593)) (node (node (lf 1677910035) (lf 3244381) (lf 1677910035) (lf 1677910035)) (lf 7583703081) (lf 12175256455500821782594) (lf 62129453998121)) (node (node (lf 4093911069) (lf 12214255623) (lf 4093911069) (lf 4093911069)) (lf 8120639543) (lf 12396576851988690042896) (lf 139104396091621))) (node (node (node (lf 1122437) (lf 16980484317) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 4228341791) (lf 68725718605901)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (lf 3020251173) (lf 117111478853827) (lf 59930162520101)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 1053962173398212802) (lf 61030211084363)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 745555) (lf 62129856929871))) (node (node (node (lf 79791760533807327459983364) (lf 17114587327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 109963645616186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 139103053766813)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 4899528771) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 12214255621) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524872212) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 14966579355) (lf 13422362641) (lf 14966579355) (lf 14966579355)) (lf 34638576115755) (lf 121510330671253) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 139651399532616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 34088887451696) (lf 8523603999)) (node (node (lf 99516071190675) (lf 3178821) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 468418346611163144) (lf 7047258185)) (node (node (lf 120407194837147) (lf 16643981317) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 4058707078566841499718) (lf 68727060930637)) (node (node (lf 3422855203) (lf 17046683665) (lf 3422855203) (lf 3422855203)) (lf 4094124085) (lf 14564368537) (lf 508967238281003056)))) (node (node (node (node (lf 1204359) (lf 2039929) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 121510733373595)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 136355146301546) (lf 129204361732267) (lf 129204361732267)) (lf 55530236715075) (lf 999920078052524192)) (node (node (lf 2080563219) (lf 3318163) (lf 2080563219) (lf 2080563219)) (lf 132503030849705) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 6241624093) (lf 13422362631) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 14027448521) (lf 139104396091565))) (node (node (node (lf 1105927) (lf 2089087) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341879) (lf 12839352759550854397980)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 31337759301641) (lf 1105925) (lf 31337759301641) (lf 31337759301641)) (lf 1482805) (lf 6241755211) (lf 61030076801099)) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 6107586579) (lf 7584210991))) (node (node (node (lf 7379382255801213173892) (lf 17114800369) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 128655343566906) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 16980353229)) (node (node (lf 29138736029715) (lf 3178801) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 581699) (lf 7449894983)) (node (node (lf 7969822190145161560200) (lf 13422362629) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 8191210140627843104918) (lf 14630469649) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 118761551593620) (lf 140203773485263))) (node (node (node (lf 1417349) (lf 3318163) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 131955623329876) (lf 128104447402149) (lf 128104447402149)) (lf 32989107322912) (lf 14967070879)) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 128107668906181) (lf 7584161833)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 12416639143) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 6644097059) (lf 100065759117336) (lf 6644097059) (lf 6644097059)) (lf 33539064504365) (lf 16711885001) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 16711884985) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 136350717116456) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 851282596235411612) (lf 122060556427418)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 138554572243056) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 6778806307)) (node (node (lf 87421443301523) (lf 3244397) (lf 87421443301523) (lf 87421443301523)) (lf 1080961229026295952) (lf 129206375243971) (lf 136905372803273)) (node (node (lf 14832345243) (lf 14630469639) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 132505178579145) (lf 9298240007368016167084))) (node (node (node (lf 581639) (lf 8523595838) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 14832853205)) (node (node (lf 5570207763) (lf 3195173) (lf 5570207763) (lf 5570207763)) (lf 7315365933) (lf 125908377247941) (lf 486444291670442020)) (node (node (lf 252215324504653832) (lf 1089553) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834789) (lf 7315529805) (lf 486447590205374506)) (node (node (lf 6375596055) (lf 11274616849) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740248) (lf 46734814781461) (lf 7449960527))) (node (node (node (lf 630801) (lf 2072825) (lf 630801) (lf 630801)) (node (lf 819750800901554310) (lf 139650460008506) (lf 819750800901554310) (lf 819750800901554310)) (lf 1144019321196298398) (lf 9298154428528259072156)) (node (node (lf 46732801122323) (lf 3195187) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 113263121064070) (lf 60480119652390)) (node (node (lf 50031738740763) (lf 14630469637) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 6376005711) (lf 68726792478821)) (node (node (lf 10625473221738958618640) (lf 15704342545) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 5570617367) (lf 1144046262788145326))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 125358956118106) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 140202699612319)) (node (node (lf 117110136348821) (lf 3293515) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 8560226109437932765320) (lf 66528037642341)) (node (node (lf 837756402579759250) (lf 1105937) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282290327) (lf 14966972615) (lf 139104396091627)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 1117012018828214424) (lf 16175145169))))) (node (node (node (node (node (lf 286739) (lf 811059) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 138548666662936) (lf 55528088969251) (lf 55528088969251)) (lf 8389107741) (lf 51133398212635)) (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 139652607492186) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 3615931174303144902723) (lf 1826977)) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288703017) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 62127843434573) (lf 130307900350637))) (node (node (node (lf 172037) (lf 8389361724) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 51133398294605)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (lf 1053937981860438178) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 819738705199775878) (lf 3244399) (lf 819738705199775878) (lf 819738705199775878)) (lf 3557187603) (lf 129207314768067) (lf 1117020815994978472)) (node (node (lf 14832607389) (lf 15704580202) (lf 14832607389) (lf 14832607389)) (lf 101717107974313) (lf 6107603027) (lf 1957999))) (node (node (node (lf 1122313) (lf 17114718431) (lf 1122313) (lf 1122313)) (node (lf 3154436131) (lf 136351656640566) (lf 3154436131) (lf 3154436131)) (lf 69823216672799) (lf 139103053766869)) (node (node (lf 5570256915) (lf 3227943) (lf 5570256915) (lf 5570256915)) (lf 11879686309) (lf 8412670172896167501956) (lf 130307497435301)) (node (node (lf 101715631349909) (lf 11275378728) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986900) (lf 13758980293) (lf 131407411765419)) (node (node (lf 12819112095) (lf 12215001142) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 414377900465750036) (lf 8523735087))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (lf 4228259873) (lf 69825364451407)) (node (node (lf 83417800140907063963435012) (lf 3309885) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449468967) (lf 468418346611163204) (lf 1908841)) (node (node (lf 10404369013426366930962) (lf 15704563818) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 30239992635415) (lf 6375989319) (lf 68727060930661)) (node (node (lf 1335331) (lf 16644186232) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 6308806678) (lf 62129856716849)))) (node (node (node (node (lf 1204357) (lf 2039991) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 414381199000682522)) (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 1777873)) (node (node (lf 30238650343447) (lf 3277149) (lf 30238650343447) (lf 30238650343447)) (lf 91882494582086001678942224) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 6241394717) (lf 12214919222) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 12396716465226540220432) (lf 132507057823949))) (node (node (node (lf 1220741) (lf 16980484285) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 128654940913716) (lf 125906229469349) (lf 125906229469349)) (lf 8523341883) (lf 68725718605853)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (lf 4094009387) (lf 125907571876035) (lf 55531981545509)) (node (node (lf 13745439023113) (lf 3187075) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 1679437) (lf 61030211084331)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 680003) (lf 62129856929839))) (node (node (node (lf 79791760605864921497911300) (lf 140203773386943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 14832804045)) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 5302198343) (lf 129757741613220)) (node (node (lf 7969822190145161576596) (lf 12214902838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447589) (lf 14832738501) (lf 129758144315562)) (node (node (lf 12819095703) (lf 13422960712) (lf 12819095703) (lf 12819095703)) (lf 34638576115739) (lf 120960776315076) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 119860995244116) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 34088887451680) (lf 12913288357382577569822)) (node (node (lf 117108257235091) (lf 3195205) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 468418346611146760) (lf 7047258153)) (node (node (lf 102814874558611) (lf 16644087928) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 14027448523) (lf 68727060930605)) (node (node (lf 6644080675) (lf 17046839422) (lf 6644080675) (lf 6644080675)) (lf 4094124077) (lf 136903762026697) (lf 508967238012370992)))) (node (node (node (node (lf 1335431) (lf 2040041) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 122610245001371)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 827491)) (node (node (lf 3691175955) (lf 3342687) (lf 3691175955) (lf 3691175955)) (lf 132503030833321) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 10805813403) (lf 13422878792) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 132505178595529) (lf 139104127590605))) (node (node (node (lf 73735) (lf 69826438225983) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 139650057355316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341871) (lf 12839492372788973043740)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 117111747322053) (lf 486445941139456068)) (node (node (lf 18143619751945) (lf 1089543) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286643) (lf 7315497035) (lf 495455339820105802)) (node (node (lf 4228112411) (lf 17046757502) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 1744981) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 2089209) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 131953878499386) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551833759) (lf 16980353181)) (node (node (lf 46730922074131) (lf 3211569) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 647239) (lf 6644359207)) (node (node (lf 1269787) (lf 13422862408) (lf 1269787) (lf 1269787)) (lf 103366442524836) (lf 1695823) (lf 68727060930667)) (node (node (lf 1318945) (lf 14630920282) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 120960574849172) (lf 140203773485231))) (node (node (node (lf 1679493) (lf 3326211) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 136353669906516) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 17114587343)) (node (node (lf 99516339658901) (lf 3162443) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 128106595131529) (lf 8121032777)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 12416639127) (lf 13893198023) (lf 110016824881924623630434348)) (node (node (lf 3422904355) (lf 102264782405656) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 14564270233) (lf 16175194321)))) (node (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 138549740404776) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 139654083887216) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 876643)) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (lf 1080961228892078224) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 10805813397) (lf 14630838362) (lf 10805813397) (lf 10805813397)) (lf 3825541145) (lf 16174948557) (lf 8855504637150434525356))) (node (node (node (lf 1122439) (lf 69826371108926) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 119858981978166) (lf 2751782947) (lf 2751782947)) (lf 69823216705591) (lf 14832853197)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 7822338331541218279556) (lf 486445941139210276)) (node (node (lf 252219172996694024) (lf 1187973) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661834773) (lf 6241755205) (lf 495454789460115498)) (node (node (lf 6375858207) (lf 11275477032) (lf 6375858207) (lf 6375858207)) (lf 1116994424628641944) (lf 51132995510293) (lf 7449960495))) (node (node (node (lf 237573) (lf 2072817) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 1144019321196232862) (lf 1826911)) (node (node (lf 29139004497941) (lf 3227955) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 113263053914246) (lf 495453140192641062)) (node (node (lf 50031738707987) (lf 14630821978) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 7449747535) (lf 59930565189709)) (node (node (lf 10805829789) (lf 15704662122) (lf 10805829789) (lf 10805829789)) (lf 105015911211163) (lf 6375923735) (lf 1144045712696787118))) (node (node (node (lf 918828892453732484) (lf 3227913) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 128657491050586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 1144036915530023070)) (node (node (lf 6641530511650192507012) (lf 3342667) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 16040714439) (lf 132507057873101)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 4094074925) (lf 1794139) (lf 16175145137))))))
set_option maxRecDepth 524288 in
private def p2466176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7625186b697b711d4135814097a71a6435b85c90b821d7c5ed485b8d6626fc10989c304062f4c40e885a97b716a45ea485b97b2274c2f789cf0e0e277c34c86b70eba1d544f5885b13c52f662d285c517af034c1ad4bd397a617d44e74bd592f624ec05180d701c22b525e9c4a10bd6274a5e8c41313962f3e194880a9797203c4e34bc9822604fa5dfc6990eaa1bf435b4ae183b6037c09d4869926221a2479cae10119231e15c888f856611b2441c82513d521d626485e490d7044c2f247a385720acc23a46b393be1a6435989e30eaa1ea4374825f040625ec49d80b1015a028c35b86dd0db61fac3f6823b03d211e429c84e30ab60acc13f87a30702270c10b83b3074e22ec45e88c11376271c433886b10ea2efc432887d11e6003402784a501ae04f23d1c25f12f624ec05880ad01461b7436d87eb0fda08ec23c853909c6156c13f83810f4621ac434888311de003403584a510df0c9c06d85ab068e06542e147a385b225ec051888f118a0234126843302321b7e190836c8d67080c4ef86990d661b7c4e1820d042a1e8c4f787bb04be25ec49d80b1015a028c36e86db04760a0c38f89cf099a134441c883b05ca06fc046888f112221ac4378869119a23e4463800d049a0c9c21f880b051e16d4583c73f0e7214dc28647a390a22c1c4f546df93be2f2434c86a9016602c4056807100de0e9c4e38bcd13de21444f587a30eba2f2c35b89cf09221c7c27e82831006132411d87a70dbd2f363dd8b2697971a645cc87bb10b227ba5e4c699016202b413f828904761c7c4e78bc789a61b825e2c0df068d1ace10180b1015a1b9c37586ed0d660a244f389cf076a17bc2fd89c313a626ec5e1c0e3169d2f061f6846e977f25ec49d80a30216043c55e4bbd872e2eee19183ed06892ee642889e2976f22040354bb58b4a2ece07185c297631c0c5d34baf9076109c1f04ad990ce2b625d6c4d30bc12eae20188269753038c1a34ba789421ada47bc92f11ed108624585470989107e2108079083d2e962a784be9747153c2624ba18d9a258a5cfc04902812bae3268aea972f197c5594b8b849e0a12599c4bb0bb12ca64b2875d12c12c9e21a883a956710d441e49338052009412286fb04dd225e5aa895888cb2ccc4b683a308c921e659d896088cb2ccc0898111129a20444ba8029004e009443c8949069a05042328403107625c43d88b2690f325344b68b5512b22acc4b68b3b12c20094013881112ea050443c897110be2ca44b48945167e0e9c117842f06ae104c4a8487992ea225c40f882510f2218a44bc029004a11942358b97171521e63f08b3b12c2018c0308029004a1d4c5ce894504e6119c41d89330f76225c3ba887912412e7611787150d952b8e571890a9653217c594870b12d11e4e20d84190f252e6e34f86f11733134c36d4b9790762cec3d887bb12c225a44b28b95845e1c543bd86ca96530e8c0148025165209ca5b7c55d16dd1e4e3c9807e922724bc4894b93886a2cfa5c8c08d10f2225a5c7c3f907a92e3640485c4971709cc4a24b898f8a20e25c3c32106912e160bd83e897071e3c03f4b818ea620925bfc4bb0d911e563c9879495671bdc55989549667044c5994b7d8f622dee34b86da96f3134c5bbc6970dc12dd634b87b10dd21b725b9c44f07c52dc617c80a096df157c41c47958f2a01fa559c6e70dd61be44b08ab312892db625d86cc96d71eec3724b69896e173a454c92f11512d9e0e9846096cb20f42b5883a96c702340b1888f115724c44554b618ece1ba458b4b5f8bc215a441c4b5d8f6e20e25adc66310792d6620983e296af100c1a64b558056009c5a74b53845e1c6c3654b51897a01fa5a7c5a50b892d361f98826969714943114b498962173a5a3c79900fd2d0632f8838963f00ac0138b1e926724e4499883d107615ac5a04b45874e0dfa5a1c63d0c392d063e3808c967f1ec441d4b3b8d2e2cea59ec76712c12cee01580290d752ce626886da966f1a5c35d4b35925a231a599c80f12992cc61918b2f8052009c1a44b2d8976140a595c4d70bc215ac36d4b29861a2c9e42f8968964b16b43308b2389ae1782590c4c90db52c7e2d385c4963b135c34f87bd0db52346457892911a12c6e19183f906892c6625086ba962f1a5c35c4b1585ae0a3a589c6cd0d9615443c8807e96231b343658551097d2c3e1518750961b1a643aa87389617171435d80d304060d72584c6990eba1cda583c75d15812c1634c873e96071524162807e960315243104aff8922170257ec119022e2af257dc0d30b852be610186ce95ef0f8c0e9861c95eb05ec30e4af382260db2578c4a10b812bbe122836a95db003410a8ad295d7192c03f4ae9882e2b2a573c74b0ea20b442a4807e95cb0be41004ae3926222ca570c88f15bf01ac435888295bb1ea436e4adb90ce037456cc86500192b5e293874e95ab0034569c06b10ca24bc4404ad1905e0f82567c6fd0d712b36446892f12012b2e3c5878900fd2b262928ac78cf61862562c43f10752b0e3b38ac18806209255fc4d90a42123a55ec24904962aee006808d10d224c44474ab9911e023255bc48b0e912ad61d68152956712ec11786cc95631bc45184aaf87422832556c6f114e92aae1c6839714452aa65548a8d0dd22a6a554c6eb0de22a2a553c02f019a06640be808f00fd) (q (ReplayFast.packedGroup 6 0xa8c1f04c9184060d12647c4af0d91322664486da991b0fac4124c8b8b5a29ba644c8050bc9321e25c86c8990b04241bf4b8387d20f840cd8ae68f3b1e445c1479b8f3601f43ce4c838e022fda22ec07b00f21e7a22dc45d0136116a640c4d30bcd111e2238c7f8cda20f263ec65b0cb201fa63dc6550cae01fa63cc55b0bc131de03d807d083931d637586e098e70fcc52a4b11962200cc3664c7188520daa637c2230d952dc60218b7098db00bc01985d498d70c8c1908a38911b24bc4464c69891614aa3c9c9630f2628b2633c02f0066175a491c92f1245319632083ce98c7023408d88931252229a630c3230689317e25084e686d30f3c320836898bb0c845794c5b8eba208a62cc7531045315e18687f098ab18945a6436986d2314e31e83ce986302cc05684c909a630c25e5c6e90d6d0da64f589d3016602b44bf80930c4a1a2442b886113c60da44e78bcb1846276a5e5c7170a06140425784de86d327bc4f187b10b4a134c37985e50dc620ec1b48bca965b17bc5964c518d3e1eec6034c4f8d2e1d9c5d34c478f4e1d2a32ec42710750f3e03680710c4a275c1e7865d10a620c44168c46879f19441e74c09816602b44bf80930a02140c25684de96fb1e9c60446b38dd22df21e7c9d713d61acc4ed86251846278c42c89ef1046209c3a983eb079d31363d886da9897012427547358f4e20ea359c73513d6189462589ef0d662d344e54c4b8e6a18946268c4a965b1c5c5964c4d87d6209c4f54c4b93ae198c39a8c4a9823109c2178c10989720d4048808f00de01b40498071107a20e45598427085e1e9c4e389cb07c20f8c0bf801b003a0a9c29487490ef6203c4314c498b5a2eb2623c9ef079f198c2d683ce8e6b214c416883113ae18944f7865113a6169c33183cf8e6a183441e8157084e0f3c6084b2d816602b45964c4589ca09ca621c42f107531063aa8c3e9617277c3aa8b0a987f1a6435c4c3d86d21b8a61dc36d15fa0daa448c891011930e626985e4986b1c544df4c338212178a359c8450d6530c627d89ce8d67203442c89e71862189405980ad012602444bf806f13c621041f083e30de230cc61a89df054e1ea434f801f03fa137c61b89eb105a191c4e985a5173617044e784910d9e13ec4ed86b30eaa1ae261bc757104530d661883e310820f8461986150e9220b44f587530c4a208a619c62501260244047807100de01b40bf801b003a0a9c29487490ea620b441189ea986320c44f58c2f87d630aa616c5ad17f130ae312882698530fe44134c2787d6209a612c7130d2e276a611c767104530863ee8748983f03ec0aa4c1d8f52306e34f86da98330c841a24c17877e0d6a60ac3bb01f60efa609c213162d30461f189ca981f1e9c41c4c0d8ea61ada605c7b11071301e12286dc8e6b182c40588390a0a1cd43d38c0698131eac603c74913bd30161f683d4980716945d64c0184260d325ffc24517fb0c341384bfb8b4a178a5fcc1130bc52fde18687ec97eb16942e04bf18f5620e25f4c42710792f8e25085c497b31c0c58c4bd1892217125dcc5a50b852c2e34c86b30d712b4e3dd883891031eec36d486786520db242dc7bb0db91ace4ef86b3137e216c4f38b0b15a622045e889bb0426270c1f587050702081c108869917c227ac20989cb17b22ee434c897b1276028c0ed85e9139e01244334bb988de11d4217830d177227ba5e8c3eb0426270c34c8be30752271c1f5838104062f442098809139610a41b5826108d9220635989bf1616084c4e18203110226ec5e9c0fb06b9220635989bf0426270c101835d10b6279c35989bf0e0a2b4c1c08b0b040e08444ef869912f624ec05180d317d204345e9814103b617a44e7886797e200344328867110201ac3af8bf3893e1ada5f8c49517df132c2754bd38d6626fc5e98b0a97db16bc56c4beb8cbe18625f4c381027a2f4e02485e9139d2b4e35989bf0426270c10183571616216c4f386b3137e277c1f58bd315a627ac3ae882895a7080c10989c317d226ec34c841313962f642f489cf06b6034c26980490e0a13ac276853915a52f9e0898bdb88520db25e9c3eb0d6626fc10989c31616216c4f389df0d322f4c20989cb17b22f6c5f34be981f60d6a5edc2131386080c29f835b01a603ec56989ba97b316c45f44bd397c6277a569c3a5040e08444bd893b014617a44e78049092a050400681db15a52c2e42d89e70d6626fc38282131386080c4ef806d127e274c2d28bdf16162f641ad83570942034c1f589cf0b8617dc4dd8101074a02d45ed4b0b93be1acc4df8211040e084c4e1885b13ce1c144e98bdf0d321694101897b1276028c049807100da24fc5f589eb17a226ec5e9862517da0d7458581010936007405a80cd001a14ac4328867110201ac315862113ad2f4e5ef8bd30b86126c5ea4bed93be080c35989bf0422081c10989c310b6279c382869913a616945ef838117d627ac20989cb10160cc41f58bd113762f6c5f3cbbf17cd2f6e103821112f624ec051849b0b7e00344328867110201ac0ed8bda97d7274c5ef85a50d3225ec49d80a300da24fc3ae86b71762126c4e785f713762f542e1863300d622044338865001a02d4080835d07d62f825f4c33110152f460a483a906ba2f444e34be790be278a5f2c75310652f8e4f58be18eba20925efc6990ebe) (ReplayFast.packedGroup 6 0x9c26b8c7390a6e1cfa6b7c7870d9d35b602484ee9ad71a643af87389ad3084c6304d6784261afa6b2c7b115392d8e1718b629ac715e46344d618d462aea6afc7c3107535761cd83f586460fd26adc3490b7b20142de86ba9ab31ec45624d578b5216ac56c45b58b6a21b26aac77700d624826a9c70f14c535463528d4f8b66202a6a6c243047e2aea6a5c6cd0d920b3c1194d49861a11b21fac3f51a8f083c1a24d45861a0e4c2364d43887e0db26a0c69f101534fe07c85d89a7b110c22088f29a77057c56a4d398a862eda4ebc9d70032005400b88fc9a6f129c00688f49a6b0c8c4054d2d9a5a0582699c4a30b8134c643688fa9a5f1a5c4054d2d91562ae2695c89b01cd34a61d083971415349e693838f0736288a693ca0b070e2832692c32906d515f614a874c8ae715cc2be85009a4710a41f9846c9a430a8c5c14d1f94aa10a41ea4d1d8226179a68dca430eba290268cc3a5009209ca68bca910e0a288268ac79d00fe344e25e86ce9a230bdc17d82009a1f0a8c667874a9a1b333c3a44d0b813e15e43a8899b054934262be84de90b71a7c42d4cf999f2341e217883c99fb33f4682ca990eba2a42681ca99153e34063d4873699ff07340be4cfd953233d45484cfb8d2e1d7435b4cf9956628e267bc931123633d634c86b699d333a4549875d151533ce21f883c99e300c4017835a99df1fcc3fc874899db1c043858a8c80af02b402b4ceb99d628341c589f099d70e7c1c489f499d31d5c3b38a8899cf29044d38a2299cb27f40898a3e99c717540d285ce9617122c25889ae936f01ec0be49b38d2e09142eec80b0dc217741b749af8e92266c3d249ab8d9e265e0fe8996934f084c58d49a386b60d641668234933f149c247499b8e920b143a84997858208ca4c9c32908520e24577498f956e12f429487489317084458b49878642338a4c1c6fd161500864b5802092ff256c4c5497d929e261a4b9c9731305257e4b7897e926b25dc4be493192ce24d2497c957126124b64a5892e9253250c496491b92c624a248ac9471235242e4a9891491fb257c48548f9927e23f2475c93d11f100fe016803e806b24dc01a40a1804623aa02bc02d00ad014e016805280ab00b402a404d814a0132025c0a50095013e052804e809b00dc026404b806e012a027c037009d006600c80a0802f005c0504015802a0282010c9ab0041262e4cd8020930f263c0104983936600824bfc9af004125f64db8020926b269c0104931932e0082497c98b004124b64c180209253268c010491b930e008248ac9930041242e4cf802091fb25fc01048f992fa008204bc0970041025604a8020808b011401040438086008201fc03f004100d601a802091d724d4010409981320082020c041004101ae475806a801b23ac00648b991d622e2046c915011921ce48a887291c7245447e48879252221a43bc92910ed21c64948870912724b4449486d925a21b245fc92d117d229649688a4913b24b444e487f925a21fa46dc93111b52386498891a91bf24c448548dd926223e2466c931119922f649888bc913724c444d4895925e2252465c92f1195230e49788c2914324bc450433391c20cca46dc8dd0665225646d83329127237c199488b91c60cca046c8950119221e449808c80d7222c0354885910a01aa43bc88700d5003643b800c90e721cc006487190e20032436c86d00192bf601c8afc957b00ec55e4c4f8de6313a432c02910c931d634b8c748f271e343c94ae1872a2b825cdc7a917352dae34f8b6a8bf70ee42fd4c138dde304a187c0a9061d077605381dc81d3009c07440eb804e03aa10dc0290435085e0148216843b00a410e42198052086208dc0390235093601d824c894f00ac25344a580561292254c02b09511636055858c809b0094026404b804a012a2c7c0ab0b1d013e012804e81cf009c0734ba580662e925d1c0331745137e02284de89b7011426d44dd808a1372261c0330985015e01f80568b4702cc2d140ff805e03fa081c02f020504060178100820b00bc082431981620c6218ec0b106390c7e058831e83cb02bc0f24053807e014a02ac03f00a92c561558b14824b01040924129808204a2093c041024d096e021825a8257010409544bf806612fa083c02f020d0c6e058831a847300c411c42598086096212ec04304b9095e0218256898b00cc26244c180661302263c033098d08de0188236846b00c411a4233806208ca651c02f194531a62a38c68884300cc21048658d2e1a84351800d0432219449788ba99c7201c19582170d713386292861899bf01442804cdd8a4a160a66dc65f0d293366028815499af1d143104cd585260bfa669c4b90da133460e683e2999f1dfc3c0807e999b0a6c1f04ccb8326209a446c88d0119332628c8748998f0b141534cc589a6306a661c4ed09de11e42544cc18816209a65fc2e905ce0daa65ec0df08160d1a65dc193068d22260358915111132e63318cb78b5a178265ac8050d6d32ce0d2869499631d4c3674caf8eae2092656c49109cd32ae34b8a7090d321a40064ca98c4a1862478c92d11e1329e16d82d906d523be49888ee994b1d545394ca3819a06640824ca180a2052a64fc1ff07c1327615383e08bf701442fd81529937044c4fd4c9980a2140a64bc2c107c1325612486a30db92b36566808c9927))) (q (ReplayFast.packedGroup 6 0xcc0188eda9e0f08541ff83449e0b0aec4794445888a32fc41d4f0385421d2a780c43506d53bee77d88229dff202c77ec6af0b893bee40586ab0b813be638282130d713bde34d869d15b13bd603a802d00620a1414482ed06353bce186826c9de309141364eef861a3bb63d887ec9dd720142e24ee988060d1a773c5eb18d93b962698c1c8fd31fa41394ee38dc204446a64ee18ece008276fc0e51dbb128c24d8ad49db71d4c3b38ed98d9e258a76bc5a517f13b562bc8620987f085461f4ed38f0e1e1403f4ed1848a1a841b7811710d93b3e07d83589d9b0fac1ae4ecb89a621aa764c4d509ae2aea763c419083601fa762c1730c413b0e07185c49d8316842804ebf8912137a75ec2c507cd3aee1f182c307d13ae60e1869485bf0b7c0f8828e9d6f0f8c1f382f5198d3ad611786ca9d670c3438587ee9d63101c0ed84749d5f0db47498ead88662232755c8251046101c202853b1c993aa635c8ea7900e0d12752c44f07c13a8e11787870f0a0d5c1ad81a300fd2bb61068aec9d43102474fc77310493a7634e832510153a6634b86e90f623a6436d4e9b807a3a7274cc7b11072159c74d803d10763a640df86e90d2e1d9c73187eb111a240435b85670a72163274ecadf1d2d3a6e3d886e90d2e1d9c3f584e30d6d3a661728b749d2f159c74ac1bf15713a4e1b682e506dd3a462d784cb0bc93a3e06a8327068d2d462e985d5034e2d42746c71b00a213fa56ec69f15b93a2e36186c50aa93a2600b80190081199e3338b889ad30e6c6b44e87805e00cc2ec4e858922173a741c0ab014a13bc4e64e818cce20e273fc5a70c1939f606580fe9cf7217c5424e138ca218f45424de19bc20fd450d842f1c2620f44c28945137a0fe41918c291c7a18c43198adf07aa397c5b281b9157139e61ca80e89cef07ac15682909c2725144de8e13107939ce37e8a169c0307bc10c43f59bc238041fa4e1387f20c8c61488251c7a384c1ea876d0312370a70ac6f51b8b1ec473143f59a0e10bc4f089691b8a0e4c1fc8c29104a18c431983f51112247c70a89a70ee938561918e729b8b0e4c4f0896907f230a470a8dc49c270fe41918e13185139d63b387ea9ce70f4c397883a9c9318cc3188d3c9bc33784724885d143d39c6182846c9cdf0e545d44e6d8d42202a735c4f109121302734c63d0ba539266f0885d1c022a726f0c3231c92287c4de8985143a286c21783ed107a397c41d8b650f4e1eac50c8de1142e1e0c3a5828b07a537861f68323177a0f4c1ea820d042a06e46f04e6792021632732c49101a61712731c0ab01521fba730c0d30bda174a72fc4411cbb1ee441d4b478f2e2d1a72dcd8d0426276272cc49d09cd395e3c1803100661b3a72ac02f0066256c32885d89ca719442e94e51807a00e42f24e4f90f60132726c58d00d6241a56dcadb176d392e3aa86b69c930e4c6838e4907260c8c54d89a912d2278421783ed07ea2ef41a383d507a62d9441d8205037202e40c382e3011a221c55c886911a622bc1488d5102c539262178e4787da3522722c6511b65390e2f4863d1b65390636d88050bc138fe1fe88269c7b0fec71dc76f104938e62488bf49c6f0b7417382709c6b0aec4124e338eca2092718c80f144538be351823f0db938b62e78e2b8916151c2604e298c3a37ac2eb4e2789a6139a712c42b085a2aea711c80f149536061018d809c431a9c4054e1f8b4e170270ec6a51015386e06983469c33132c7044e1785b609c26f7c6470ba536e66f781dc83f307e46dc4e158646384e30183d49c231b2c3678717097d383e1cc8ba89c1b203c4e24e0b89761752704c5af0bc10c26184876f0fd9381e3b98ade9c0b16b44054e038b4a1782700c42f1a8b0fb46a24dff87d60d1a6fec5770a5537c66f886189bf71dec3644df991960a426fbc58b0eb21faa6fac3eb17c937ce30685350c2137c60e686209bdf221c45b4ded8a0a1d226f5c199019a03fa1fbc32307ed37a61228d249bcf1a7434d854315a92d8e191834707aa0f4c06e81b916c537963c1883287ef0fdc65d4de38a862b7a6f0cab9119a0a426efc205069137763c186ce978b0c8c1fb8bc49bb70a2c3a54dd987f6209415883d29baf110c2208ab89bab1dcc4c54d438652350a6e9c3d307ae0cc40b14dd1893a13ba6e7c9c3002a006400b892c9b9b1ec453a4dcb836a02fc0b14dc98d2e1bbc35d4dc79156058a6e2c32307f230a4412854307ea370c0c483d49b8718d443b890e9b83005c48a4dbf802e257a6dec5e70bc2030c08d4dbb816e16c42f14db98e660a426dbc027004a119409e4db589761b426d9c4bb0b9d36c663083f51b5f081456a4dad8b6202fc2f14dab896a173a5afc66b16bd36a62b485e09b4f19ac5c44d99911a366455c4da5894623ca6d1c7b11461368651787ab1461367e07081409b3b36542e04d9b81c2035c6cccbb7092e21a26cbc69d0d3621a26cac5a90b5621a26c9c4910d99364607280dd176e221456c887f047e01341374d8f8852292a6c6c0a5015209ca6c5c1570c391c1e25087070b82201458c4d8985ba0b9c1364d8788fe202a6c2c5c30b92355c2518bb69b0716ac06e85c2892f16a424b85c09b0312443674d7f89421afa468c16311a20a426beca8b0f562a226bdc2990e9535e619183f71aef03941a34d75803200540214d738092) (q (ReplayFast.packedGroup 6 0x257c3818f651db6253c7b3846f127a24dc01184a10b9217040c588090b5616a42de888506d607a44364f6780ee3d864a5802f00623b327afc0130022003c7af8f6712e53d7e7b280130022003c4a7807712963dbc4a983291db60db4017803106b60d741f5846d061a251c1d98f5e9dd712847758bb09db701dc4a5802f00623b3476d896b129e10d442c89769db7004c008800f129e01dc4a5842912163dbc76d8972903b3b6403b894b005e00c440e835a9db73b6c4124ed980ee252c017803106ba0fac4a7800f0022004c7b0832912163dbc4b9882700ee252c017803106ba0fac0078011002601dc4a5894f1ec20ca44858f6f12e61894743895b0c6218cc76c8977086a3d9449e89370046209441d8b65107a11bc23682dd03660adc4794ed99ec23dcc1f5800f0022004c03b894b129e0ca44858f6f12e620943a9803300623dc476c4f7380ee252c017803106b93dc60078011002601dc4a5894f0652242c7b78973104a1d9c7824f6f805e00c47b6c41306b93dae4948f6982260dc27b0c94f1ec210d44bb800f00260044429885912e600847b3cedb00ee252c0178031191a0d727b0cf611ecb01dc4a5838119e1367649e893700461b8436e856915722b7c2518dc90d6e081c2a18d9c9ec718a44134f61929e0db40848077129600bc01680130022003c018835d07d611bc0eb814d1ebf044c4944f5d8b4e18a42e14f5b8db217826a3c3ff1a8d3d66218824b06d5223e1ff888f06893d3615083e89e8b22fc10c4f17967e00826e8c2f30e95071617e846080ef01dc0e28f44994f0a8422883e8838b3d344a180770bf2253c1908383086a0dac0098011001e3d344a181c507722454122894e98db18a45d547a3880611b2104c2a707cd01de636895b129e3d344a183210706004c008800f12be01dc2fb89571ba225dc78b8d771ea608242188ca708e6077445988b510fe1e8a7a9c321070610cc08c836c841331b44ad80130022003c4af8f4d128601dc2fb8dd112ee3c5c4ab85a5066a24f449b802f005a082443e8ab9099e17842f2855d021213b4025825f07763cfe348814a9b5f083c6d74209929e0e0c1908c6d12b6004c008800f12be3d344a180770bee37444bb8f171aee255c2d2893d126e008c3d1887b10fe223426785e10bca157408b84e7093a124c442886907fe08241a24d77880235da3d1c0130022003c3d184031e3f214c4b94f1792ae1c24782c85912d51e8e1a3834501ba24f449b80231e0a21a4102820900961e8a782c93d0046124c2658bf509ce13ac29d8f3f009537d633584cf0bc1374600780110026253c636895b070610d4789832106da04646fa8dd112e537d64a7843506420e0c49e89370046100c41d8ac117560d145b28cbf0c623c126e8c335129e0c841c1843518da256c0098011001e257c1b68109005e3d344a1802d00ee1a440a583bb04be1a2408c85f712ae217c0108ba11e3237441828f0d1bea11b26e8cf13127a24dc0118ab9111a21ec458804b03ba11bc1ff87a395be3c546e84077866a3d344a181c50776004c008800f12be097c636895b0b4a253c7a6894306420e0c49e8937005e00b4011800f0f4601dc0a6810902563d4c749836f0bca06ac1f58347068a03740f48ec880ef253c0098011001e075c5e0807712152f061c18429178101de0eb894f070601dc1f58f1708dd01de7a6894303c2075c636895b129e0c841c18073005a004c008800f00623c7c237836d06d63c4c23983ff022e046411d8301194e0a0c373885312ee01dc1f183e102fe190442f86870c3220cc010874512ce2f763d5883a80ef25dc78f893d126e01cc0098011004601dc0078461013e0bd41f3817f0c82217c34386191066008429587531e32379455c896317ba2b7a78fcf17129d1e8e4a7838318da256c2d28f4d12860c8419a893d126e01d4039802f005a004c0088023001e25cc2128403068e0d1407280dd1ea605340eb846f08ea1e8c21884331e3e21945958ab9111a2b7c46a8631061e1db44154f53929e0c841c180130022003c084812b03920db40e7842907c6242a6f3c93d126e008c5fa86bf1bce1aea636cf4d128617b463641c5805e00b4007815102aa07140954f4d929e3d34007801300220e0c1908f5312e63d247aa897e9eaf3a444344f558c4a319a78bc4351e2d3d4e4a783830642214c4bb8f51886a2bca7a7c8691d2d3d367a68bb512b53d360098011001e00cc0178f4d11fa18f42eb4f4d9e9e3d447a689769ea32acc4a74f4f9e9a198c4bb4f4d8026004400788531e972eac4b94f4988062ea27a3c62517553d1642b89769e871d9c4154f4184260d2279fc20f15bd3cf63e0888c9e7700cc01886e70d993ce6476887b009a038c2524f378ee2359c79ac53f10453cce05c81609e63102471d4f2f893e14ec2734f2d806600c438a86d09e5700cc01786470bad239643b88e49dff169c77f4e55801e004c008897f0bda3952794c63110453c9e5b18dc29e4b1594791c47b0a192e86373803300621bf45d04f218cfa186278fc03300621b9c3758ba09e3b0e0413f4f1b8b4e170a78cc7b70cd620fa0c6c473031a11b25eecd9717b93c5e42989769e2b14e429d8bf49e273c3c2378f11831e062c5dc4f0f832a06445dc4f0d860a32fc3f64b5d8cd62d72785c3f310493c261fc88249db7) (ReplayFast.packedGroup 6 0x14c44b18077006600b40098011001e20444bb87b10d66134c75984c9125e161427e407380e600440078013006200bc1aa892d06f224fc4af853112c63d544ad8077006600b440889770b4a1bac03a8707125e13f428184c909be34242fb85e10aee24a43318bb5195223f2383c53112c63d544ad896700260044007893f12be1bac1bc802d00621c1c269894718ea08ec14240758a62258c2c285a112ae1284713407380ea01cc678885f084934e633185e297df2dbc2c74379805e00c41bc8f3a892f16ec40580bb03da22521bcc9670dce14c44b18f5512b624dc011837912d634e44a3871f12ae128434b86b716320aec1068d9101ba038c0728bef0a7a150c24b84ef15b23ce643d804a97df24f449b802315be2edc43e8ad900962fba6c8c93d126e008c2e285c91012355c2a18d77176d34e6373853112c624f449b802304261c1c6098dc90946126c4a18327064a2b644368adb069a0ffc200888495b714c44b1849b0946084c49e89370046038c79c8d91056e09ca4a1c53112c6084c49e893700460d246a380e31b211c1e2988963042624f449b802309422c643838d67100a201c34e869b0a8617146bb8d4715b50de649f85310fc21c943f089670026003c49f86e71eaa256c298807700ea00cc01680310e460de47b5894304fe2044180831b12ee027c04d87b109be04943f785850bee13ea4a1c37d00ed0de63f0853112c601dc03a802f005a00c42138d3904fe08ec1bc8b7512ee113c4a9832307da2ea4237894303ae32827aac013001e00447b98f5512e53df640889769eab0044007801319e224b47aa8baa9eeb10e44794f73806600bc32885d69ee321444b54f5f88061e4a4b3cf5f12cd3dae298896300ee0dfc11d881116ea25da7b3c5a510153d962d285e49ebf0e040178031072e3cee1ad894a9e5b1a84351886c9db7186476cc5810e91395e0d881b3107934e6177831a9963124c2e24ba18ea62b02298c53112cf24fc4b7494f8f522fda49fc80f00ed18263d58c428a6300cc0188cb1002600440078531122a3cec49f8021061a18243f687a91262395c4a74609802600440078531122a24fc010830d1e7600bc01883eb06ba24b420189731cae182249fc0130022003c019802f00621b3c3a9878d12e6209456083eb06ba252a40ec327101518264b387a90fd914c6008800f0026182449683970a61182603b802f006215861d3835a8a63004c0078011005e00c429883eb06ba24b420183ff08020fb44b98e5712ce1a7c304802117421ea42b086dc8c131e3479645618026003c00889670d3e242c03b893d126e01cc01186db127e207400581f303e21ce46b8873f10161d4c5db85611e5a23dc44680210a1a06ac2ff860902fe302c5b98976903b097c03b8361103a305e462824c927f01dc03a801105aa0b94153883b1d4a25da40ec93d0046233456f82df1ae114c60198031196214c22dec2e50b791e4e0f981e9068916f616c846c8a63004c007801104be01dc1b0893d005a008c01885bd00422e8441289731cae259c3d4869f0fd61fb439b87390dba0c04182830b03e208ec126827f166a14c41d683a7119e2214494892d178a0b7a2dec0130022003c796878d129d01de49f802f00260044007803100ee252c7af896b0b7a258c1ae83eb103a251c79687530f26253e4128972903b01dc4a5802f006216f44b1835d07d63b6c4a78f65127a24dc0118f3b08da11bc1838303048a0dac40383710dc21b740d78f751ee615a40c7854311e516f60098011001e3d7c4b58edb129e3d9403b894b005a00c47b3846d060216f4497881d0e3e3dc4144823b07663daa40ecf651db6004c008800f1db23d9c23785bd125e3dfc2368c17056e245440e830312b63df469c85f7128534e62d28edb129e3d9449e89370046044c0ec8bf906e217942b3823d111a34e46cc4f7f9db6253c7b2832d022e0db27becf651db63c4a7bdc32d1eef16ac4054c178026003c00885bd125e3d9476d894f1ece11b41808f5f12d63dcc11d8f71048a245240ec81d1db201dc4a5802f006217c460b4f71805a00c438f82828b7b004c008800f103a257c3818f771ee216f424f86970d6d3dc60098011001e20744af8f671eee1c0c7b28edb08da0acc58b45bd9eca3b6c0098011001e20744af8f6708da3ddc7b982d90e0611bc7af893d004616f40c78adf11ae3dc4187895b04c235fa7b9c94f002600440078f651db601dc4a58d25121620947b94f7780260044007881d12be1c0c7b28edb129e3d9c237846d00ee24f449b8023056e3ddc0c78543110a2edc45f8f7b06e20dac0d78807065a0cac43684950d76085c135830309de13ac2ad888c9ef724f47bb854300463d9476d80130022003c40e895f1ece11b415b846f031e2b7c48188d70e063d7c16c8f71061e256c13384a11ef313bc275855b0b1d3dde7b28edb129e004c008800f103a257c7b3846d056e1c0c2378077129600bc0188f750b7a127c29e877109de25cc1338f6f128e0d6c4a983b3065224a4099836c8b7b004c008800f1ece3dd47b28edb08de11b42de8f7112fd3dd64a780130022003c7b28edb00ee252c692890b104e3dce7b789729ee324f40118f7115be235c017803100ee252c1ad8f5f103a3b6416c830f04be17b41df4f719db2076c2f689428b7b004c008800f103a)))) (q (q (ReplayFast.packedGroup 6 0x3c6864095801e0252020c00f0081026600780988087003c0214045801e011263ec00f18f91e76007879c98f7003c63d4b83801e2e0a667c00f199d1e56007879495d7003c5754b03801e2c0a589c00f162501fe007807e95cf003c5734acb801e2b2a574c00f15d136962d28d2e9b3b15442604d9b8982175a6c8c6631071362634c880a9b0b151c2944d3985920c6a633c19b02f92ebe16082a495db0e1c60c49778aba3a523bec8530efa008449a87b1126a003c47c8c431216104c4bb87830f162b2c576883f16b6197c47e817307ce1d14575861e95db003c20980430082109c21a8b5912fa06641bf835d074e08d24bbc00f012e331c5d7496f8cda10e441f482b880620aa4b5c4a309362bb24b3c2e51e9d0d8e4118827107220ec0c882bd0b821504444891f0eea3bec19f81bf100e02ec1e286db0dba159c0f982e506c602344454963965613544adc511090d254e34b85310756252c4a949578bca159c2f143ab962e262c1d549539a9a2ae413682b715bd252e1218d890db9250e08885e3127b06cc09d493784c209ac37086dd028204f416e81af1a7100be35c8211040e00bc3f8826b028204f40c7810d15a900be49b818f02760504086826b10da1fb4482802e926f01ac442890710da1634086855b0bc914c610883ab840e2b52181c5a50b8a084c03b849b06920d3440383271e1e1ae443682bd11090b8e1908265902225f203bc20d064a0d22039c113027500c63318d06805f157c2c6402d8ee6008e20288248027072409240118cc62fc2007c02d12ce14c44b1807700260044007802f04be0eb41d38929125a00c44ad80e3006601cc1a4800f0026004403b802d005e0e9c49683af12be0eb4494803112b614c44b1896704be038c01980731aee3d243758697127a24dc011820d1b0a09946c886b684cb14c44b1893d0046128c43b890f1dfe18e2039c0e30a62258c49e80231012171425184a1093601cc43d8bb7009e076c0a0403387fe08541a640318a62258c0098011001e01dc016802f075e257c37583a7125a0eb4494825f0d2e259c1b0893d126e008c0188e870bd2255c2698c750db60b9c01988fd1e5625cc2018e8f0f26093446288c910d216bc7488b2b175a06f404640338022003c009892d00ee0d8449e89370b5a2c945d686630cca25dc4488853166a25cc7af824c8063004c008800f0c4a19447a5402f805a004c008800f12d623f4132897f1dce00bc49683c11caa17b44b98f471d0d00be0098011001e00cc017803106ba175c1f586250ca2209c4b942658a62258c2d680130022003c48a86ef0d2e00b44b38077127a24dc0118943125225bc1098211040e252c1d5895f16562b6c1328c750dba13541818bb91eba18ac313897315be2edc7b78ab915b2254c17482e31ec20cc41e943038a62258c377893d126e008c06b8ec906060ba4138813708e509962988963040e084449e89370046090c1328ab9111a3e040708d9b0c4e2b7a4b7c013001e00444a18929122a00b44b380771b3a25bc1d58c669b3b14c44b180130022003c48a8dc90936128c37786971632250c49485ad12ce24f449b802316562b6c6d286dd1f0a36746c48bb9157218ac56f4da58a62258c56d85ad0026004400789150dde1a5c595893d126e008c1218d4d111a035c08689011eba1c1c2f2858d12e625dc36c8eb31ee12b6e0888ada82bb057421681c09b3b035c070826f04da04bc6d28adb8cca2fea4a1c53112c6004c008800f122a1bbc34b802d12ce250c03b496b8a62258c0098011001e24543778697005a259c03b8adb12b625ac4a1c3b10752257c4968ef904263d546e48b19128525ae2d2853112c617fc0098011001e24543778697005a259c03b89291efe0eac4af8b2b1f06381c36e8d9d022204347828dd1040e09bc136812f061a36945dc896b0c663dca6cec53112c6259c0098011001e2454377802d00ee3dfc1d5895f0bfe24a47038f850d2e1b747c185a516562fec7be8de703b63674782c7c70f6a3c144bb4f85860e08441364de78a62258c0098011001e24543778967127a24dc011813b027e038406b8da508e609b417482071d9136962988963127a24dc0118307060609ac6d28de69efb01dc3368f7c9c0f3e0c2d2853112c6004c008800f122a1bbc34b8b2b12ce090c11f8dd117f6381c0ec81bf027e099c2394e07848608fc6e885a50a62258c377893d126e008c55c8ec911be035c5dc85c51f0204ec251826503b618e47038b169ba324f449b80231ba13e0e2d2853112c6004c008800f122a1bbc34b8b2b127a24dc01185e518ea1b6c088810d0486353455c849b090e237435b85370e5a14427c0c53112c616942e2849b0dde1a5c49e8937004604f40a08111021a076c6a6826f04e208441818d9c9eff004c0078011125224544b38c67925a038c7aa4adb8c7a319a4a1c54109362b6c03989429eab14c44b18213182637241a68349057a10047aa4f6187da3d827b9c85f12e53dae203862f104d3d562988963127a008c2a0849b00e62eda79dc66910793bd621783789ba3044469cc10d1d9133c620580df069932a674c8020928f095c17d8dd0927f18a42e047078b5a34e21bcc7bb10750d56180880280eb125434d86ba80e724dc0118327064a2b62016c0130022003c49f895f06f201cc0108ef5122a) (q (ReplayFast.packedGroup 6 0x17dc4dd83a309c2169437e881f12f6028c49d82031f6a17142e184a309361abc01789bf1f96271c1d38fcd9b9e3d9c193896b067a36066c08ae09f9725ec49d84351e262bcc31c8ee712193ed606980e31f693f264f389cf1f7f1a5c5d84fb586ba270a6cdc5270c3136062d2897b014624ec4e785f7137604340718bb50b8a0d3403b849b12d6084c434818f10fa013c0a04b7d98ca20ca09ccc6510661ee441b856b015e3194059865f0d2a276c37e897b01460fac5be812d0bee17b44e789d30cda3efc25085a5111a0e842e2887b1162012c09c87e709dd2df60578c6501661a544ed86fd13062df4293897b014624ec4dd83a31f6a11b4237830b061a3d1c0ed88bd15be2b444e984a30d6e2e3435f8c118d3a085a568c0af18ca02cc34a80710bd230446cd4467815e31940598fbd0cbe1a544f789e308ce274c2f6861d02ae2b443c18de507d636043d388370e960a2c1ee83d7139536064f780910126310c4e583dd0fba1d2a568c6190c3a0244037809300e2277c634852b0f56175c00f883b18222a9c153842715a1119e6328fbd0cbe27bc4f1846713be1eac6c08753105e1cee4ef883b1886109c4e583e105161cec7e3c5050c3136064ef87ab015e319405986950122023c049883307d6310c4e584131b9e0e5c6c089bb0bee2e6c4e74fc58f562c9a233c9ef08ce2e4c4e3446793de119c4e58fc3885e2cfa233c36118ca37941f587830e561aa405780b30cbe1a5440f897b0146024404780930826373c1cb86f11b0226ec2fb89cf0cda19ac7df8fc1086e2ae4446889111c222c459a846708ea0c3426986db0dc61a8c126446788ce07743f6806500ce1de27e0c97b014611b42378f13060a36e27dfc66b0cda25ec05188370f7211bc7898db89f7b3e5c4f74d8181c62e346c0834c9f771c2c5fb4be588262f927dcc2a311f12e361ce8ba901c62e327dbc2b708d93ed63a987e510660fac2364fb383b211ba7d8c17b07cd3ebe3ae86b89f5b18b44114ccb8816332c1a6472d8b4e18a4411860b0e5a20e27d5c091011e024c314867313ad3ea63b386b69f4f18a44114fa587d60d327a7c6ff1e9d3e8e0bd86209f43198c4eb4f9f815e02b40478f949f3b19044314ddf864a377a11ec32b047a3c027cdcab3138d3e6624886c89f2b05540a980cb02553e4e1d28049027930d605980af19b5302634a86250b810d8e05980ad1f2a3e4c1b18c35139e30244e985a50bc2132428087131f2f302c4f14c3592f602cc05880a31276134c5d685e71c8220142d885af0f4e1ec43dd87c5107a1b844f189df03761dec6a68c351005302660487130976278c61887b11c813e4e7c98f95816602b404986e70dee3afc4e74f93811e0244049866313ae02bc32f80b30d2a18f44e985a50c8227ac312866b0cda25ec051893b0b82124461885c31046209c0c88541057a2b7c55c87c70dc60b9441d436386c6276a608c06f00e220cc30e8aa7082637aa49bc0fb0ba50d8e3758815016602bc7c989eb06c61a545cb893686c73a64375897b016602b4051893b012618941e788230c7a1d4c3ae89d313be16942e185c106c6124425087a7139e3e5c27d4937938e20543758f9313d6369c41a88631822270c34b897b016602bc051893b0d2a197c41e8839084e10e421b87a70f76221c44689df114e24dc4e784d319021b846de8ee3021208ec5a289be926f02cc0568093126e3afe2808ebf0a0524de37586970d5225ec05980ad014624ec04980710e3e1fe44df83a11baa3e547cb84fb09222adc35d86b7098a1dc42e98bb701a603ec4dd89371d613e5e26f848d0e913e563758697040e08fc35d8c75092230c27c9c697016602bc0568c6510be1a544f1865f0f622dd4359883f0992134c6188435139e124428086bb03d23e4a608c697016602bc0568c1113d6319442f869513c6197c3d886b3107e13242698c31086a273c24885010d7608347c94c11866a20d405980af011e01bc0368093103e100c5608bab17c210943a9862513be1a5432f867f107220f43d38c110c2e1d227c9c6a912f602cc05780a318ca217c34a89e30e4a197c3d88b750d66097c41f896f09ae10dc7c8c08d1f1f23241264f8d8f0a12cc3a4857f091d3e2e20983e09f131d5439b4f87834a2e947c2c01d02013e0e151874e9ee70d6c1ab81a31ee53e061ab8f7f881e104403f4f7d86b60d5c36586cd034615447b9c2d100fd2b963a082cf15ca2e0a7b8c2a10fae1d2a7b7c2a107c20bf43a54f6185b6397209cc46d08e2062c09c81dc9ebf208c413876d07fa2eda7aac3e307d2069c161807e9dc739042f085e70f8a20142d785b11dc53d3e3aa8ba68b6b154c0d3807e8b6716cc2da45658c1639fc41e8565036e02e40c382e9110e224455c88af10da365c0b08d2d865e202a308c6110c1606dc0c48d2c97e71dc45f94f4b938e005c00a801912f93d1e41d8b651cae0b7455c4f2b94b631c45244f05805600a435f4eff928226e44444ee79ef60cac4364ed580d624843ba4ed38d5a3a9a763ced50c393a8e4dd8017003200544944e9586420e0c1b54e89834603fa743c7a9145d395618588f29c1311e4704400f801e3b1a703c00f1d112d1e0078b469bcf003c7694dd1801e3a8a5a8c00f16a135d60078d749a2b003c68a4d0f801e343a690c00f1a41025e00780969a1b) (ReplayFast.packedGroup 6 0x210c4e386950f66134c1c685ed1376044c68e886b1d22201440485b10dc230ec0df8abc9c771ec44f14b0b896a2c2a6d4c4d31911360600d817c98a701b462989d286d320f4058c1bb0bc501b601789eb01620da42fb89cf0b4a1fa424e806c8fd3101c1d8c633104d01b62d287e913de0ec4036897b01462d7c396888c80db02c41b485f7139e1fa44f7806d13ce0ec401789eb025a028c49d887b116224045db81dd080a17e41d0804b0dee134c41284ed0ede2fba2fcc405104a0adc23a449d8c6212742e043698fd227bc036836313cd01b63f489ef016216dc05980af06d217e434a865f00da0edc4078f9e87631fa44f784391b0220f2036c06d07623e6a036c0af015a01b40aa8153019604126c0c7e90cda27ba626c38d06e130c61828e54922f1dbc18587ec8fd300bc4f580b110ae279c42c89e3015e245c31280b31f561a542fb89cf0e1218a42d2883512f624ec2698bad0bca06f461886db189a1a8c35085c509ce02dc2ae800d0fd1313626987090b4a1794318863312f6028c49d84931022271c08b8c9515b207045db4c3192f6028c40d87b5154d245e5fa85a5122d26fe07381dd036636ea48bc0b10922245c05780ad18622ee42f280d30212053248bc85713ce21644f186f1016200bc4f5897b015e02b4051893b0bee273c269849d092617842f285c3021206f405b80d30296245c59586e11a9a2af44df83ad138d245e4bd80a312761a8c41381c115b23c3c5db45658d921b3c13d87288263109c39a40b1937600bc4f585b70122023c0368093026218a44eb80b113ce215c43089ef13c6245c4e38461184a270c2b283eb07e6272c1f1817b020220641ac4565886a0e2c41287530ece276c2b28eb51a9226fa612c38b06423d4248bc0b1101e279a058c9bb074600bc4f581310c6218a431985a5137625ec051893b0162271c08985e512ae245c2028bb7110a3abc40384d51dcd245e089895717f200bc4f58825014624ec61282b700d62b7c48b8c4d0cde0764219846e989b25ec05184351e8e11ba612c97b014611b4218843508662a9e5c887e9922e19ba058c5a5154e204405841c1880a38ea058c9bb0b4a27bc5ea87e90b6e20544f783630bfa13844dd85a5005e27ac5ea8863038204c4318863312f602cc05880a30122023c49d809311de2b7c202882511060adc3b982bb08da276c21b87131122200c3d38c250df226fc75a8dcf186b038c1a64c25900e16944bd893b0db61b7426a81f3094e21b405d85c497ab044433685e2838316940e08aa796be20444f7481b8ad636a20e0c9bb005e27ac7a489c30b4a202c40a81310c6218cc051893b102227bc43181c1080a2b7c1e7883d0cda1fa21e7c97b014610dc21c8ab8838316dc40a83630bfa309401789eb137604c431886330b4a25ec05980b1014624ec412888310061e9c41d896f086e224455c8adf0ee6276c75a86c9137e124437c8e2f0d42171406b886c82cf08a41ae4131879e16944dd802f13d6028c49d813113c621644f785c301ae03842e0882710462d342a082bd10ee2b7c457816703821fa64bd80a31b4e2ae4396c4370f8e20ea0e0c1110cda395c21c81c08acb0da440d8c35181504c62d289bb005e27ac051893b0b8617045da882710460384248854113860af43a9876700d6276c47a86cf0d92080c11786e7137e15944f7872d09a601242f284ed02621fa2396c6e7094e11fc23c8c4c8acb215c4f3839f061a346413984a7025e11e42f243cf8b4a26ec01789eb014624ec1e789ef10b2215c4f189e718460e8c4ed85c301ae03842e08f6310462d3456d8541057a1d4c0358877154e23d445784a702c211ec30743cf8cc616941e789db12f6028c49d8564879f00bc4f580af0bfe0f3c0598093011e20d433f86950cc616942db8bd50bfa218c389872d13be1704632c77b1f312f564308f968acb170c2e08839093615925bec6291c3d2b462938fb8954f169c31485c301c6270c2e08f631046124424e8493057a1b243678bd50dce080c11789bf009209bc0fa898383e6202a441c753005e220a233c40508d901be2ae856b0fd500be0578c65016621744f3885310be3ef432f869513de278c048808f00de024c038866313ae119c4ed86fd130600bc4e985ed0c3a17a430c852709822b442eb8753105e1d146f58aa71f1611841b983570273080c58b402f815e3194059885d13ce214c42f8fbd0cbe1a540478091012627bc33189d708ce276c4f1866b0cda25ec051893b0b4a00bc5be813907d6310c4e584131b9e0e5c6c0812d0bee3f044e78437086a128474e8ab91122171445280dd02363d5a6c0c85d13ce024c048808f10be214c7de89ef0cc6275c233802f16fa02bc63280b30cbe1a544ed89e30272310c4e584131b9e0e5c1f585b712f6028c49d89bb0bfa3a3c0718b8d09c236041a6402f90ba279c429885f1f7a023c048809313de198c4eb846713b61a5c017885d13ce02bc63280b310a6217c7de865f0d2a278c4f7808f0122024c33189d708ce276c3a9882f1f9217dc4dd83a309c21bf44bd80a312761adc35c820306ae3f326c0cd8112d500be42e89e710a6217c7de89e313de023c04880930cc6275c23389db0ea61bf458b885d13ce02bc63280b310a6217c7de865f0d2a278c4f7808f0122024c33189d708ce276c3a9882f1f92))) (q (q (ReplayFast.packedGroup 6 0x22dc0ee5041906640fe20b903d882a01fa5b6c71b16d940ee28388f29a272d1c6894c1586ae30541ae4fb7857a3eda11ec389047940e63e687cf002940de3a4874f05ee1f346e050358dd61be450b4ae5951e1c1450f402f805e2b922dac02f0b693d560178f549ee700bc7b94f81805e3e027bec02f1ef9003e017800e968f00bc5a34de7805e379a6e8c02f1ba12d460178b509a2b00bc68a4d0f805e343a690c02f1a4134360178d0c802f00bc00b4015805e005200cc02f003131f60178c7c8f3b00bc3ce4c7b805e31ea5c1c02f1705333e0178cce8f2b00bc3ca4aeb805e2baa581c02f16052c4e0178b1280a700bc0294055805e015203fc02f00fd2b9e0178ae6959700bc5654ae9805e2ba2819c6eb042a2c5c15e8344a0631a5c37586b6a05f00bc324864500fd40b60d08ece9f5f1a647d7502b872a3a3a814c2cf06b936fe01780191b7d409e017822f1d6a1b342a88f72a04b10d454f5023a00e201c1b75021886a0db26fcc38d1bf13dfe0178f7e9137226c45940db9202240c482888d15be091c06d886ca03f10a46fc501d805e2b2c3a54dc1805e00646e04cd183a6334280dc6ef0d2e406610986baa02f174c2eb85e909814056017864f0ca601fa809c02f002a00643be50118e9e1d2417b82a4a01f00bc00b80150032242a806c429071a30ea805c2f50549402601784bb1b661b243668ce30aa60b3c03f5007848a1bec3705005803e148c1535003805e147c03f8643200305b430e4fcb83923f2a7ffc19f03c93ff63ab8a2e9ff7074c7fc4c5f8e06317a7fcc1cb0c393fde0b983e69feb0a6c3a54ff38f7628ba7c6c71f1f193fc61d189f29fdf28cc1c68a229fdb0fcc7b14feb823217927f4c405061611b27f3c58b093e139a7f2cbb7110a223445f89871e1937e61f98329169a3c2c71e8d2507aa0f4c2a181890eae2edc2de81f11bf13cce307860b03723cca7f1c5a5179d3f8674c8a30818b03140b04fdf859a0f820fbc1f705213f763dd8b7a9fb700bc293851f02e605ec03f8ae5012d3f663dd80709faf341c5124fd589a61bb45bd4fd3944a0ca45114fd194a6084c5074ce799ce28327e7c383072628327e6ca570ece294a7e5c0cf02f93f263b38fc1975628b27dec6ed0dd2299a703c02f002a381a7dac6971f693ee634b8bca9d0f3a1c5184fb58db61bbc3748a1a9f57068c2124f9f805e005c00c801512e53e3602882869ea30bec6bac02f1ae926ce37789b298271d9c60943f584be0fd25d4c39d175131761c58f50870b0e1462e4c3f8ec230fa3edc02f033201fa3ecc7d9013e1f6a773c8071dcd14c6014853092d700a44b54f898df2301a764c03d1d91353601d8d4c8a2b14547c64f4f8d323e226a3c3931a8d262e377898a9a1716046854d198e1e3462440c69f110137563778dd49d2f1a647a74977815625da5d7c03d1d2d07e615881f88ae307f45d744ff89fe15c42814013819e004a5b8c02f16e135d600b8d749f371bc43f84f97865235027abc40318330e0c60c4f49848a3a52797c0d506913a7e3d487ea9c7701241cf82729a3b1bcc77240ff803603fa65ac01d02f9314e421861898830fe41a34b2d81c60e141a34b2181f62c3e1d9835a856b0ae415a826c95a307f411a49ef882620ca472c8e5081927ae59084fa93cf03ec2eb49e385461d2a433c42910cd277e237847505b60c3a4edc4a117e9274e65a85c0939f0c841b749cb8d3a07a435c49c78dfa31024e1c7c710760b9405749bb87f63a7a4bdc2030d7124ee00e80fe91f30adc15e84748e770ad418743cf87520d5a1b1c439107902ce43e804c815f1a5c36e40ad8eba1a645f080a38d720fac101835681271dac5db40718d2e1bbc603406d8f56320a017c02f13d601b44e98071139e024c4f3885710c22cb44f789e31d32276a049c06d13a601c44e785e911f1023e0c7846e80e301c44e58c5300da274c05980af011e27bc04989e70bd6203c34a89c70cbe33ca049c093005e27ac03889cb011e27bc21783f300da274c051893b06c617b423788251376076c5a68b5b08da150c15b8dc2811f01c44e58c5300da274c05980af10ae204442189e7138e1a540498429065217b457989ba80e301b44e98071011e27bc42c885713c6279c38480ad0bda26ec40889c7022636a2056c08f13de314c05980af10861a52049c06d13a602bc056838107460e5c4dd89c30bda307a047c0af18a602cc03689d3011e279c2f586950cbe01c441c409188060c841a3408f906a00bc40a88630fc227ac0388c5300da274c4bd80a30122023c04983630bda1a0c4dd83a3107220ec4b7866b0cc6109c21b83cf111a275c46f88d50c322bd439d89df104e150c31a80651d62064c0c78b9f061d277e051893b07d6101c20283e115be1d8c56889de8e77314c3418af50c3200bc4f5883b084e20941f5873b15a20f8247cc0af18a602cc34a8363108627ba038c07113be23e44f788590f52278a47cc0710f76277a038cd1d0f4e21844f3885913de0d8c3418c530122023c049888313ae186457a852700e223e2441c5ad0cc62eb2038c4d310c2279c37b802f13d601b4051893b012601c41518b0f0e9614a43a988830ef617fc4118407080a276c7978dc29a3b278c71d8d1d13dd39560c98dc29a3b215c4f3870918a601b44e9897b016602bc051893b1022) (ReplayFast.packedGroup 6 0x107c8a8c2d300fd453e89d865f228243f422f809f18d2116c85886c5084e0dcc310912906b6452a8a6ca5b154a378451a514b907a43fa8a4c4d3189544ee8a090fd2276117a4a0cdb71281451e54c8757153d43f642590fca28b41645fc89f6a2870fcc1ea5141813a31a487b4c058646301287fca7b14ba2a6451b83230d3e3d9a598cb3112a143f6408861d0c32072c634809f08b142c687e8ec7210e05ec89f861907b620cc2138491216243fa89fcc69091602627e8cfd11449445e2698b7aa1fb43f47fd911708be44ec341913da10e44a4734513b813e44e66348618a26f033c09251338f762a5a88bc84b222d44661d98358a22f43f484381cb225218642a3848b21de130287ed117084243f488c512d802a008288ccec7225a44cc2109118a26b246c5df8020a267108487b84910dce2b1c00c80151f3e33de498891b0eba33da898c24515b944b688b8421084e1144310861907b620cc896512f872e0e0c523512d892243fe32f90fea2570e3451e49b7803200544db84c4a22f108430c884b08b6203c88b512798ce20ca88bc421224e1864425865f084e124442f9116a24f10848938618a2530334879512789221b9c213884b21c144966748824a2473a6454d454b89e6152c26351218cbe20f288dc07b00fa108a7fcc4f10912130a763cec71ff6005c7fc91212202446a890c6c5221d447e2018a2ca23b0894169511b9ff23b1c7fd801708a2421c1ed883318d2446630c84912229445e41e9106a22b197c21390ff8dce437a7fccec71ff6005c7fc86c521fd444e54d8a691a3a2a52888caa121f729ac54b8b9b15393fe6880809b1ff2006c87d84f50ba643cc84350fb9d8e31a400f90fb098144266749109151d42c642586189ff33b1c00f8ff921621b14885910f002e05e40e9861b18d2147c15184bf0e961c4c3ee510f85f2443614e8200a21711442298016a1633fe47638427092210847c1861903a6005c5b884512161442654b87551539441e87a8aa2a1fb20cc1ed8620a1eb2a4454c8bbf153d42c614e865f0dce0804101883d152242c454c4ff99d8e43f436290f518d2440400b81d322023fe400b510593e22bbc4fa4ba994b2293c5d489f6a2030bf417a874aa1eb43d488081d321fd440e5108aa3146e0e6c5108aef1495440630d816d21ff005c5b882f5040143f600f84c5084243ee03d90f4a1f30fcc65750cba172432a868d0d11545432e35d90cb152143d687a90f783a6072c30d50f5803605f431050f3833205f2878d0ed14612f1e5e38a6ca1df13d42e94b8f86462e3a876ca2f1a3a289a875c2011022096a763cec7013e0274422845ea0d30c343d49068833f05440a9819f020943a634f86dca1cf169453a50e58d3e29ca871caa1153a2a5c50f8a490f5242de34f8f88a15b216c53950598b4a293a763c09f215a3b1c1ef90590d8a1c5485b50599d8e0f6c41990ad003e109c24886e720b21c7426085471f062b1c30c90e18cbe437e41e90cea1bb42e486b50db9512298c86cc4d31101435e35d8cfb145e084c50c50599d8e0f6c41990590af23e0c3738491215a216486790d58cbe2fa282cd0ad1d8e0f6c419885902e60f7c00f801b084e124437386190a2e1494260807f0e3e416410182252172432c86150d3a1a234a48698379152d434e41d90cb218e00a467d89dd134a1e8c51750d186f22a52867ccfd15494336863883aa19742e441d86bb218d43263dd8a94a18f1eec544507595462a9451b8d2920e9406680c8a36a187430c55250c58ce2186280cca2120322a42861caa314422a446828ef9146d43061da904aa17b29ac85e8a9c9fbb2a7c5498a8b21763f72856c817215942fe5108a91182628da85ecd1d152d42ee2698a669c972a7454b8e4b151d42e634b869f151142de100837b04b542d6552885b152d42b63388845215a218a859c35706ba0ecc08050b18d321aea851ca9d21462a82857ca7114e629d45df8a76a15b42b428b9040a15b187c1ed8832a15728cc5188a2f1736289a854c397214f0c8457750a5953a428e54b8bbf151d428620b807ea13f14ec6e1509d9682186284dc17303460f9a84cc63d0bd216847348fff0d29425e55e836a995332a448d50958aa61d22686c07f0a3e3432849c74b0efe333c7fbcf7f1fed424617c8460a11f0724067812aa11b1bac057443d8e262dfa21dc43b087a2ae2845c24321131efc36e5071802e41c2843cec718d21882842ce1b0bad420e38a902691d308ac1af444991d2112269dc1591a7542061d08d48a0ff0fe4657507d91b2277a83dc25306fd41e634186810b9d41de2938748a0eb100c2375073875a015c0a65071802a006449a4d9f83b6367a837c8bf110941b62939010a0d706840f250698eae1fb2833cb4d07aa18946c55065850e0a14163831aa0c701fc25e85cea0c31a0c2e9505f8bda40542e94f3f80ae3cfc0a850038cea400a82ec7cf062a200a79ec7c31e79396678a8e58a0b718a43075059813e027403f817f0a4a415c18e879b05a5415e3ff87f905a5378e30e861902e6147c03f47a388061e8c2378ac117560adc7a3818f1bc5333620a8ccca0ab0e9c7b9505387460e344fa505187462802827c1e108ae04840ea504d84461b32825c22106ad41263db8e80a08f201c1e94df9885237e214fc29f002d41161288728a087)) (q (ReplayFast.packedGroup 6 0x1f6c06691c39af602528dfc38d237d4706894835ca37f10a457751bda1be1f2c71587489fa72eb45354c6b98d63f4a86fc85f21bd46ee6838a58a373421c6f791b3839a44a28d5c65f2369437e42c86e723561244867865f2366437a8dbd11b06b946d641e91b390721eec8d151b1871a44bc51151af94b610fc52451ad9482290c68d8cf4a3574454870c61921c21082855c42f14a5426649b8619215642628d4ce2b0982153c30c51a7885e296a8d2ca59085e43428d1c42f14a9467e1098a34a2fb191c5d14cf78cf619f467b5169802a05f288ac63d174537a652d8aa1143e29241c784291bd1438630c9173215702746344ffba2fe209c62d8c728fa31ec43e84f9d94ce331454947d18f762a4a22cc6710b05113e40b844f0c823e743e884b50d8a11647fd90e10916113c2a78491222a2114855864300fe45a423082f505de0b4a8b4c625084e0f6c311865f107a468a855c4af0c4a109c8b490ab1756455a88ac7d10d8a11647ce848b089e153c321807f0d02188c1ef83db20ad082622582088fa311647ce8ffb089e189424887d1222a191c8be4ffb89161d3c8808ab707be188c0e98ffaa22b113c3209114a15f2fd4857511588b23e74870854b0fa212242458491222a218c22888490031445688a84510cf600623e8c44f0c7a1f42865c29b0e9d1f463e88641089d1f46227854f08b23e7424584890a961f4421384910dce467c311864307be0f6c03f8ad720ae080c86551a397ea29ea8d0c5830031467e22c8f9d091612242a587d10922074c88a9101156e1f3400c47d188a2114c00c867b0fa2160a8cec7150e3e1302870c1d321c1440e5258a370642440a7cec44f0c7a3e728cdc74f0e9614943d3883b20e146661c28a06a32f19ec3ea8cdc9f3b113c5d18ba50e2621147ce5195a2020a6c8c5c74b0e9e14943ee4d0b87be188a427ca430eae29123facbab2315116e5fa897e88b3113c22c9101108a1fd422d884e8feb007c3fa8d0b03a60062427c44f0c7a113c422884f174a1c4c7ce51938c261d242c087dca3230e3c57747f5803a149c3fa445988b21a04227518f8c8601fa87bc5a514f1116622790f708b14636539837914f5462e5188c37145d46261ae8357075204028c3ca9706f22a9222cc44f0c7a213c362844f0a9e2e94708871b0e2611647ce5185949e41642e051838402025a8baca4f14f6378451444598c82153c708854f0c8601fc312881121c2438c22c82f505de309e61382d2a1fb0ea41ad48499092160a7fdc5810031213e427844f1ff6184c87e91749ff7113c31e8ffa9f531a5c7d45105a2fe1a5c35d91051fa22bcc6734de994b629246f48a1ea3032d3452c517f969a294a8bed1091046428a22dc80f08b5213e227863d109d33de7cf8019002e005467b50f7803a122c3fa50e1813a072c6348622909f113c320884ea1632fd4538484f889e2e8c210842709221b9c42790e12161392e7638e4aa163113c7fdcba3084200743fac7f50c453b1e884882299c32fd453c484f803a1fd442586228feb06740e5817c889f109c76390b119c2213c3629101089e12d47fd884d0fea45c404c91788feb21348808af51bc6187404c829b07b61d2c16987f50fb9213642690f6a2f7151c3a7444fa162213c8808ce11d8e109c227917b03a645c48be84af224145f68bd81d3216244042278ec7084e45643a48581003245e28bdc44f2162213c6708ec7084e366c57a8619126a45643898f16889f21346708453089e42c442791010d8a3b1c21384911b362bd430c897f013225f428f91591c221c6c6df89150b4a0e3457785c505c6034c6e7916f9efe0d72427d17d109e3fec670917b22de45c48588ec7084e45fc2569120a2ff38ac31083df0e9d45f6425917aa17f42fc54f517b99c242c47638d9b15ea378c14d917b0e9604c449a517ba162338487bcde3053621243a5484f99c242c47638427084243dc7d1861922f61d244278581003244828bdc2fd156e025a670cffb21624404670845ea2f300548904ce19ff642c4763884b19c145de0da88f299c3440430e8ce102fa01e4805874b1092117a8bac1d322e933866708014a28345648a084bea2eb212c22f51738c321874715912921dd45be88090b0a2d7297451b8323068d448e5468aa322462a828a0c07d202143f617e8748a1633b1c85890fd084e450425a908722c605ec4269121a24224d28a8c97d126200848988914a2833b1c85886c521fa45448b2914122d611828a8c09f05ea0bbc6348fa30c42025c1ed8173096645428b5d16522c64504213844b22d61c4c257916f22e300542bc8fa2a2df3c5c49a516b8cbe45ac8b6c671003145ae8ac8fa322cd45a625983731f01459e4bf8c03125d4596339916395ea44fc30c515594b22a548aa8aa0a2c32a645368b9b153d45265368a21229228228afca6514324524500515d952e29246288a1ea2b729cc6578a74a277297489d8aa49b43368451b51598a8e122c25f5157954a2cfc54e5155953641fc51951538f62295a8a7ca5915463784519514b9076297489dca99153e41fc51b50fda28242c4362842721fa116c22f809f18d244ec32f914f0c4244a41b9868306b637bc8a5514fa28243f422f809f18d23b1c17782f508b642c4362914f096a12f404b915506e618841ad817122a5455607a80f322a7) (ReplayFast.packedGroup 6 0x12442ff84f509e612ec38d84b90e26003c8a7917519b648ac3d88ae3a45634a46218a0f20b228945fa8bc31d720c344b78eb308ea3c540ee8ae30c71336e694917513da25d452e8a9f1442471c51b8d450b8a3184186842d0856037410284751d92075c66d85e099df0eec67788129a87044c6a14cef87760474902922519de39848d5513da34a2a8a730c6e709221c4c38a85ff246e398438a871309221b9c92085ed2279398652e8aa3154a288451b83f906460e6c1a38e61229148de2db9237247249068af888106f248fe269923d885e293291dc88110b61eec34f837904761cfc0df82e5051607c41008099016a134c4aa8ec8a47317b449b523793da25d452e8aa315322a945108a6d09a60fcc1d08bc7104a1d8c3b2882709d6370c1339233831e11d28dbcc0314ed46ae08e92050e2612fc8ac83bb0e2a489467786c509221b9c8db90ff22b246ac30c51b7a36e034c894861b246648c291acd751c0e0dfa919c65f22360d5c1d488390f76457a918ca7b238e1712903c9ed12ea297454f9207154948be4a09140a45b216c52a522b94ae3784518522994aa378451740cf819e01027fecffd1461489e5108a4b048a2f1a912ccef013a31a46f84d8f9b1e29725e3ca990d3e2f1a911c7d124062b14910ca55149a347452b521d94ba2a948a38f0aa437458455151c78b4a29ea8bcd1f1107133be08e8cef07764814362921b1db648743a591c92442488c30e86830ba6471c807842f22f1488e8ff8d15052a45a2910cedb23921d2c8388935238e0a542e986831a2a487e0b8861ca43b1e9c3e7900f188641c290dc11d19de12f490a9204a43329b490bc4d30dc5485633a861d0fe646f2677c11d240a1c4c8ac8ceea42737845628a22a42303e42e9520f81f2417a76dc5251db53b662928ed8a41b0e5c51b520b874e0d5a8a0c3f71b85187e8ac84bf22821d243a782f700f6006c30f809d0fb9482682f83bea40f37e452551dda18a19d48ee861ca18b14948624c338c3a034432f8c32a3071d2c7a891830fb9481643183bb90a60eea8a1c61d0c4219ec634513987a606dc0b150bb9406291485d886a9e431fbc15b87ea9a3f0f641ea82e105210eee1dd867d1a3e3c8430e8547108246f268fc67d013a44e21ddc11d0d8a0eec25e84bb0ce6187442c8d1f159220448f39111802a05c48ec807e9a3f216489481571022450c8888d1f080643c28a1c35d07d6444468fd113240620948a1875714aa0ca468f514394ae0ca48f99142a40728ec5228b9b1485479e8f392019b7e005c8078f9f1e96008405088eb1bf147e659789489f97134c8034d23975a28ea1ddc673023a1b1424886190c3a151c8ac912909ea13dc279871b0e261a540cb81e500fe05f47e5812d02a20aa405a8381102247e487183bb066a0d741f591fb104e18c431985a50b8a009c073889f10ee02a44e28d23139147e656491f90972187442091c90e9647fc03f91d922d147fe03c8171012e0a928feca59143a264c52351fb93a2256453a8a3d203e293a8fcd15922820bdc00b51f78d761adc3b591f5a0de085a8f9c429148945f62148a3c9d7317140c985c099cf0c3450b49b78652291a08ed1f522fa04746f88e2b09ea13cc33a8eb90c3904768fa917d023a26dc8f98ce7106645cc1f586830cbe19c473480d3220a068c28f8e2b00fe003c27b82c9059a0b0c392901d0f4e3d4413f8381107245aa673c9b723ea45f4262842100f601f43108ce702f943868708d07228b29ec5258ed7141143868a28a388197032c02049b7a3ea45f408e844f21c219cc3388c690c4246e426289b700f601f43928fcb1066204c20e83a720f546e634191b88c3f05f414f85810c3d471e17b851f23921d2c14a91c685ef1d2417b874ea3eb047443191f3a22a19cc8d486190c3a13d427984210d2a070c8b951f18f6229146798a56995300547cf8017195241c28f7c295012e47b61278200a3d7291451891e9870e0d1a8f1c01523c5479e3eb91e5a392025a8f1cf9f002e246c01087672061478653c8a351786281a8efc21f0401477604d87dd2379476e04d87dca3b31f5c8ebc2950e9547560bb8094a3a708ac1ab51d194823a6452250df8af631a26b4c67519ff19c400b411da1be04748be8d69233a1c7c03d8547235218846f88cff20721d226b4d0df0e4e13d408e917d10661fcc6b484b71bde003c0d1841d058640728e7c4351471473652e8aa5146e472e1fc83d8a3930a7c3a5411da22a04748ce871f0a8e130c8d4910520c147166f8851f237a470e33a861ca37b05b40bb91c300fd3f46122908c9ad310843a4411da1be1c9c27a8fd1096e174c08e87f30cea471208ed0df0e4e13d408e8fd10ba6441429284b722e6197c6b487cf20e2341c8074d698e9646f414f91c7052a35a47cf51c780fe0a940798096a37b03f407a807f1af624d4683890aa20b18648d986209fa31314210807b00fa18643108cff19cf006c808411da37a153c8ce88111bd2437c2a78e6b098213cc8cb87cb174640bc6bd919d0b9a189424886e719de1d2c30a829505820b0c1ae8c6b1ad202540688109023a339c675910514b210a45234d69802a37048078dbf1b9e246c693c3f31ad1339e6358d2719ce294c5078fd11b91339e5ed8ce6a37b46f427a90df0f961d2428f84210ba6210c8e2c61d22e6))))) (q (q (q (ReplayFast.packedGroup 6 0x44941f58cff87c20a7467f4ff98fa220e267bd25724c11f4e24b8c53023a113c8a1817919ee3fe438f8e2b158e005c3e9829d049e0c5417f4ff9892e210c08e844f24c20a5c7ef924e99ef047424b8c53089e19cc2489261052e0f841f5841524be44948524497823a458c32f8d631f4624c424b811d18a6458c6b18fa31ff2025c24886e710a233da7fcd1631ac63e8c89a4c5398a6217c3628ff918a61c549278713023a116c37392631ac637c44098671215949960b98424a4c7498492a823b24ca2f1c931885b14ca134c5d688050dc1499654a885b1545498e6948bc710b628bc4ee89a512ca2a5c53284d30f4620dc371524f823a210c30c926118d20a5c04f90ea98a704747fc86c518a6218c419841524c219c433a924ea4c3186430e854702e601fa8d8c4351485314e08e8ff908b6113c629914302e620440f386c50d521244373854718d201fc04f855705520a5c92a90eb07c208ec12f871b07d61054921925f236243c44e7832115da00e41b58219037622ec74184311119497e54a8a9b195e2a827fcc11d22c6197c6b18fa31ff224c292ed25900fd496e08e8de324b3105441949299f4624a43a45257852e0f8420a8862a26b124489a5255852e0802928ca6d14963b2c504519fa33e287a13cc27905fd491641b87a2a2a34094522513f880632ba27ac2a307d1116e08e844f08b613d42a785cd205e325e7bf8c9722dd43365208435219913d640b84f492531e9c41c893489eb116c49484f5023a172c89f8683235144fe36284bd22dd24a622d811d13de113c4945135926244d44af49298ba644fc07a893722a24914715872700aa46a46f8865f0ce24944497809712523204089897d074e48d2928c221002e0a74127831507c20d4413f52458ba6454407a80fd096e21647bf807f07c20a6c14b893122c624d48b2c65f15a5454689f80f501fa1c8c25b8f7f00fe0f8414d829722ca48ea89fc0f501fa12f47bf807f07c20a6c14b893122c6197c7fcc673092f2b4c49a445b823a113c24884970c4a153c5d18f7f0d8a0f841f1835d02f61f6c14b845a8e3b24bc49890d91269152e5528a9721b229aa261c24f2219125e08e844f227e1b9c8a884c50986152c7fc807d092e1c743908fa313de215c90b923b1f0642e43ec845919520a74928831f0fa20bfc11d86dca35b431c41c50ad802e0954886503792be025c04c809523c5125e8a884c50a5e04744f784c3089e44fc7d1833509221b9c90b92450e3e216424b90ad21723e8c10186bb206d42b63738491023a0cd4227913f13de3e8c8a884c50a5e485c92284c30e3e125c42c92171f461b9c81b90cf0c3219c4856893119f625ca856c017221a08ec12a90ad0b4a42e47ec86bb1d722d7c8ae802919f61adc8d68e5113ba1dcc22389c311e53f665098a731fb228f2929c435148d40de85c896113b229c450b8a9112362a248b390c703ce20e47b3866d0176422c7648880892f0f0c2ff872b1f0640dc4bf891b006a028447589730d2e2fd42d286bb0c661714108888500d62edc40588ff092e258c773521782f219d430d5167969e29c28a8c11d089e44fc7d186c522ce1c4438c87171c2201ec14a8fa313de215c924880f0c420f743739217047608048a852178dce49443e89217164e2b745225217a42e2992928caa5153e28844a7ca99228e253a886d10d002d459e08e844f227e49147d186c50e26314c30c865f0ce219d48b3924f802e0a74100825510254936523843521a1492e3e58d0ca48b04744f7924510c549267c18099248f1d2417b87dca48b0474227913f18a5490e9018a46a27f151c2108f7f0d8a0f841f1916f02f61f6c14d8297227d490688285d2a477025c04c8095195101c65478a9d143e29243d88070a46f3a6452952238fa2310a902d105210e31a48fdc09d2251479e52189931431308617b8edb1841047640b811ca3b329745108993149546e63b38f0a852b0d741ab83b70201047614a8641023946ae52c8ba5943a264c4088a46863b008461b8930823b0a5408e831d0e2618f45d2519794b22d345505185a27a296a18ec31d10c545865a691849bd320446f4513d904e0fcc5d58a2499df0fcc2018a2489e3187c85e431d852a0474362844f0c7a2e9427884f30e361c4c18e83bb9542315452c431d8a9e190c03f84910776189431e86730d1a0c744088de90c3f209c4118c730eae2d3452b431d8c4a47648cb831d05a60a6430f8d29102237a45fa91fa8c3f204442087490c2a0d741ab80cb077e075407691e68777153c321807f05860fac31283bb1022209c87143bb90821d2a14ac3bb052a187c89e4cdb94aa4364526461f87760a5408e8cef1066336c1f586c509221b9c42f87290c3e12f48dc800f0c32141463492050fa23a0c41d88392476468a30fc6c522b212fc63b9161244644142b04295823a0eec677883319b6124437391ab0e2a187c25e829514b22a8c8eecfc315350a5641991dd1db6003c12f83eb240a0a547c7c951132227245268a57201e1ec426982d51c8219ac3368b9919121b8c04686a10d462bf47c742959066477476d8d070cbe18740cd916900fe0a5480e92258f4e310a902ca5d153e29b451b920d09a60c8c1a380d31bde13ac27385ed141204dc09784750fce32228d5c83319b6217c3944e619a9a1b8266dc3eb103e) (q (ReplayFast.packedGroup 6 0x190c03f84210c4a124437390cb2172392c8a381050a9e116c263871f08421314340864300fe432c00f8e6b0c4a113c24886e71f823dfc1f082c105da0c4a7e0cfc119c143762018a329f8343747e043138fe60c4a176c2ed04ad116e082864108b545b62178d8ea2c3295452e8bcd1471415e4138ce088b7116c08291470c4a1244400d16119c1116e82b885708b6190408247f5911201ac469891f11fe0b7c3bc850d0e7d116e4009147020a153c227849122da12bc22d87f50c8644d403f47f58c4a1fd28b6c8010d8a451c34081050a9e18942489159097e1ca400e8623033a01fc86587f51efe42ca82bc81720ad450e7bf8294a0af041432081050a9e113c82b807f02e63d5282bc44f020a200482b84af226a116c8a3862509221fd282bd147020a153c03c88010c4a12448ac84bf219600748b687f58fea3382400c6c5228e1a04082854f0e26456425f84890c4606740bc807f100210543fe87f32286415a8b6c6c51efe46244094cd59426091451e4599975628ba189c62302f20c4c2cc8cd5003120068a3871322b204142a78681097e188c0ce807f21961b1431284910dce338440087a7184e33145fa8a5e984f2fd45394801820a153c3408623033a01fc0bc84890c4a0c4c2cc80190526309a2ccc59908b10c4e40083132341452616482fea28f18f40825135a26a432a8a1c293234144d630a8ebaa24f288454c9131149544165268a11132628ea176c2f305d91a063408104a1ff296c5248fe314f1047616483e0820b205c08e848b020a1862633cc672381434e50b8a631ada27fa861c7fd0d292dce42d91a2820b0474245801d020a2dcc3108df1224d42d61f59124a147150c412503d94da3b6e8e38bac96e719cc5b94cf795b20cc47b34b73823a0414245849716e6197c24886e7236a433a5b9c4b50d8a007424586211be2319c882865f236a0d7487f4105820a04742458cf70c4205cc5b984ab1db61c8a81bca290426284a79fc833096240f276dc85f020933de08e848b0c4205cc92e810496e712cc92e410590860412176c2ed05a51f2e14983e086fb28dc552914715810c4641e87cb17e24542082c105023a122c24b865f09220c447fc9106862304742458497020a1f6431081731be2113c25784b30e5219c403f801906220a4c17f82531025041608e848b092e37c4082862086eb2acc52041058ffe1fcc0b9865f089e12443738cf707ba04141ba8f7f095612c433880191db60bfc856823b19f642d21bac6e709221ffc3f9844f219e197c8518b730ce2006412cc25305fd04163ff87f30cbe007c00e84910dce12bc25a8715096619c47bf8019020a0bfc11d825906ea0df479f914910b63b6a67bc44f09221b9c67b90cf07c2197c81b84ab09622b4c76d50ad94c6300c538503780fe0a4c8b64edb94ca300c5394cf78d8a12cc338807f00320a4c82b4aaf871a2aba5b9d0cf125320e43dd87cb9566290a24bcdf11db60bdc00c4279a1b62a4208ec81704f2047422784970f9624a467b8491215a151c81f90c316e633fc81b4cf7925244d413c4929823a09e44948cf7233a151c31083dd0fe61d3267bc929089e047413c849721861f2c22d8cf6a1873e0c30b84f4a0372bb44be4cf7892242b430b83e905421d1c67b91c522e124a624b865f04f204742278c931252467403d807d0a8e3e8c6f8809701323dc69258d0d181e41c2494c7cb092e09e408e845b089e12444948cff19ed1f2e24b8279023a113c76d87cb0e2a434c85685470ce62dce856861709ea197c1f4829b054201fc0d18b731ee245c25b9c021181624d23e5c6c5092e09e408e844f2036450c38987cb0546327c10047cb9db61f2c494c65f218624a23e5c65f0f9619f467f874923922454497861709a62dcc4be9007100a2eb28a1c279203644d676d8497023a113c869c673248e430e30b83e2a037125c13c811d089e406c38990ad0a8e4564856861707d20a6c03f81a320c142b631090a587ba1d3a80dc497023a1ca425c903f0ce6218a7b8c1d101a133fe33e817b194e45c224bc279023a113c24886190c3a378c92d85470a4a0a6c24b8cff233a0f8414d817915ea0b348c181791ee2478c6df4cff892e116c13c811d1bc60a6c30e81790c321494227849107c22bd41668cf71a42344400b4cf7925a246c80d8914892f116c13c811d1bc60a6c22786e70d8a125c38a871b07c2097c30c85250c3a05e46f1829b0e963d443d382a915ea0fac8f791df230636fc6e78035125e20444be84d315da36a436d811710c9125e13c811d0c32149430e81791bc60a6c3a58f510d8a496c1548af524aa25cc24b87131082460a24bc09711d600d422d892d0e961e9c354872b0e521f843e58935233610dc5d58ac1107206fc2a187751232369c446427984f2217c24b4c5395a62a523e9c7bb1431125e08e8cf71ac637c424b844f19fe09e43e9919d00fa116c08e8cf71ac6499431047d38fa6314c22d8cf70dce42e4861865f0922428a67bc2790fa6047424b8c532172116c22784910dce46a4930871f052e0f8420a82cd2186428c67b823b24a9428e85c91ad21ae467c35d4cf7a172430c86988370db909e662987d3023a125c2278cf71ac637c48518833089e047462984970fa633dc6b18df10c421f6439283dd0ce2005c409824f04f242b2851c4912146) (ReplayFast.packedGroup 6 0x3f48815177a26a116c3bd9177237e2a82397cb91120e1cba8dfca3314b20c8c1fc842f188f0f4c41d828b188d45de89a845b0ef61c4c38a91a50dce45da5e3c1bd178d45de8df9176a4bf04247b2525d83fe251a92dc3f906460f4a8bbc9511392296c5268a0f144a45dc1cd8da709a62e646d488390dc6201c35081bd1a9a02dc7744ed18d463b42929c543245d385e1218e16a37f310c8bbc7a713561d2a793c3a5009204442f38bc7836604fa397c4eb09da14e42c7445b9e4e44d438987150dce116c4f68975136a29745528a99144229b48df8bc7048633143de925307e6209c41285430eca1cbc1e983d7101206248bb8c38a4a7090c11d8a5d136a25d44f6842707e6209c41285430eca494c08481bb06fe2ae41c083a915be282492bc193031e2e7a929c4d30bca3a4464085b1037e35328dfca211546292c19491be88b71c4c373845b0a95398631e923888b744d422d43fb87f60ff41e38d711a79116e38987150dce116c66dca1921b2284222dc6e70e261c543f08cdb0d5217fc92989dd134a259453284d31b4e116c33683f3104e20942a18c430f8e20dc5c88907122224845f7877509ce01946ec8635100e0cc42498e60a4a71eec440885b06f220e42b38443198a176c26a8955139a35041988d4ca497283c1c78a38a34b1b040824f278dce44d438a87130bfe3c9c4f68975154629745528a99144228dc19183f907360d1c6a08c291e1235742dd83f70a86370a793d24b234a3c9c5128ff318853c9e2ff8cdb18523c242a18f27249f3bd450c4f2787f20c8c2178d5d07360de441d883d16ca2cbc1fb89dd134a3c9a925ca5b1dea2a5a913ccd707cd471641e88390f6245428dbc7d1107545c616283e0a26b218c3fc81249d17494c5514e6ba05e1872563d17115e921167358ac68feb134c53543db908a0f82092c105024a0f6c36791c10fea463c7458aeb1bca105c03f851f1f464922745c2cd232a44d46f247f58e2a1fcc4cb874a87b70f6c8e287f50e36486a3fac3db1546049408286cf1532471454f87a90d3e1b9c3948a2115ba1b6c26b84d5238228dc1cd820312ea27b440f83c30d5217fc3208e43106629ec1f58417082a0d3403f830d01ca14bc3f6875b0fe90f6e09281050d9e0f6c913871b044608b45348aeb1066105c03f8e8b12be2bd483c865f236d406e226844b002d0f6e09281050d9e470410191c50fa2489c111822d04f62bac41983eb082e01fc745901b07b648d65a0861ca037406c5a08af4a037026404a8097125a48d480d4e8b9ee2146c3428e8aa44f049408286cf238247143e887d90e52265c913822703f62bac4198417063e01fc2cd85550a2e19748ef52278d9e470411982cd23df190441951df87d20bfc0bc8016a38b217c09251c193de08c457551a1932e0f820e9d10103a6466a8c7c527091e1d242bf9246a2433e0c15182010a4a1d2c17d87dca20740bc2eb4f718c3a18640b9851b00fd3b6e54b8c1d15392afe3128fc687cb05ec57a8ebb228d095e4668bae83a32afc04c412590c6041438a812520ea3c0c0e890710cea41d4781907102f2095c367823104521874311851f0a4e01fc7aa918f1269095e83a8f0320e205e41f284f504ad0f96213844d2205095e367899707ca08ca0e8cedb024a3c0c38a810523421b3c118822904ae3dc40e981d119a20d3c1bf88129ee3197c78190750032005489084271ee205cc20883e2a34326ac3a5919d8f4e2d028c7c1cf231d466e00a8dbe9db704940828edb0d9e08c48c1518f834a03428c3c5a518713b6e0928f0320ea1c540828edb0d9d3f7e3d38d7a9db7265c3a5874f0f4e20ec21389971db63f7a781c7cf1e05460e6f191478c7e463a7efc997002e3f7c11950758a4a1f343a44edb82f20f948014125a28e1c4c536871514422a8c54c897513da049432f86e71db6489c5e384d31902390470c8bad0f7a16c46a681af022206ec5049075074211bc1d483eb1d9d3b6e32f8edaa2bf1d940115147824a1c4c38a86e70cbe116a854c6830b9d3f0631e85ce88b720e441e8b890f7627744b28a65143238642698c8108b62eb2719c4091c65116e0dd88050b6239821a8c23122dd049622d85b70e261c543f081050dce18f45a18af50c32173c2eb81790a0a17b406981251bd63f041a889ed136a2a645108a6d14121a7c26983a5009213b427586db211604f42af853902222b342c74fc18d9e08c411487db0a36257a1a8c7130e2a1aa440987e10dce034c1a889dd134a25945328a1922be28046d384d300923b8c276853917de240448188ef09520e9409e81bd111a11fc3e386da86a31a7c3dd885b06f21cfc11d842705160dfc1a883e09cd7148404c4e4b8a42006248acd2912291c761f183e705ea0a9a22dc45b0e261c5408286e715ea1b3c30c861d02e6392c118822900fe146c38e4e4b8406265c34083e1084e4344694918d122a27b44ba89b5153228845368aa5146e471c83a869f1656332c4a58bad1582134c72c81b30eca23ca48ac83b1fe60de4400c9dd134a25943d18a968d030b34212454f925a25f44af90a91229116e08287150c7e190c22d807e87cb0b341f2445b8c4a1b3c1188997059a0f842139187084e16641bc844f975628da189c01902f2188a176d1a7107504160828641020a451c3128491100204142a7914708b6))) (q (q (ReplayFast.packedGroup 6 0x14bc759908b183a42042ad858d085a2b32326c257034e2a7c373812509071d4c3f640db84ae069c54f8a21061a2a8c1d0872909c22a6434f87a9136a25d44f680cb0dce28dc75987ed183a2b7429e855b0ea61d6c09291ef14ba0fac69a83231c8e390c2418347085a163406d8a7a87f70fec326437784621b3a12bc1a706ee095c4c4464b9886296212bd1a50196095c3c186cf0406069c1bb86e70c96097c38d822f044608b48088aeb0a3e379403f819b2022149491a87a71b461d2c152809b177a3e3a325d1a50196095c3c186cf034e0ddc373864b0e5119361188aeb1bc9192e1018783103e17fc8f783eb059a390c1fd8d29132e08cc91591750e961d3c0f387a70a4a1f7457182d50056398c6218a25069a3a9c4b780dd1d921b6a1fdc2cd0f0608a4007851f2021095e12b837714b2069c911425787f6032c8d28ac504ae08bc905841b168e1b3a12bcac5034e1f441bb80cb236a46dc32f91a30d3e095c3a98b470d86193420d835d0332186c282873684af0ddc0d391b7234646d43948ac50fa2032c8d291ef001e192c2cd85550a0a095a1e6cc43149d095e373869f0e6e1cfc440885b05620b840f885db10160f344e48257051d2b165918ac496e7310c5124b2386ee069c8db91a30d3e1c6c91e87d10dce2e62562c1a706ee1b9c39484e10fa248a491588391cc646dc62181bf16e60b944c88a0f0d3e1b6c1868eb30ace1fb429e888d1ccd0fee0d3837707f5253e621916087f746dc217916086ef032c0928b47082e05cc0d387830fa219741f141a790be032e8d2837707f62a9454f91770196069c11783a72416116c1f58caf1531069e1fd80cb0e3645dc552913514ba0ddc54f89b512ea27b48d286e7146e44ec1918e3d1e1230a43a9876d0c4a15940d387a70f6a1ecc3a5828b239a496c0db818911e5069e53684d3243239046d4823b0cbe04241bf84271b162e3a065d17707f62a9489a8a5d06ee2a7c4da897513da1ca4510894f1cda2c8c3d387b50f66032c1c083a914120fcc18688251d6211b40e0876d085a23ca065d1a5158a463c367918b0e961d2411882290ae2402c28f809b1ab20dfc03f91370212032c881835914f6069c30e865f17f52c8e5108a5d153e26d44ba89ed0dce17fc6198381075228241f9830d17ee3ac423687ef0eda38bc215842d1c7a2d345db8adf1b8622346ab8977164530ce8d28ac5231e1b3c1188229202224d428f807f220603c40b891c706b2069c6194e6d94422a9452e8a9f154626d44ba89ed146e0c8c1cd83f9068e390c8ba80e501ba2094614876d0b7639b46d8494f94422a9454f86e7129d45de1bb83fb226a481c55150b78c6618c45db43fb87f60ddc89a8989a3ba296222dc22f1ba21b3a1fdc3fb08b644d41bb89889ab3463c367918b04520dfc08fc11f00812626911898905db2a743d882ec931346946218d651a0e1e9c32f87b1231e1b3c3a482310452147c8a38d5900410fee1fd913506ee262438d9262931344d452d845b06ee1ca450784e114ae1ec44e48951234a1b9c2ff883b1072197c4c48da7216e1d4c75587eaa16f463c3678231045240448a3890b0a3e356690f807e93131ec44e4922d14aa090c34f8757110230dc39b8baf00de120429a88dd0a190fee22d913506ee469437389890e360fec85b4ac58d861e147b943fd81ee0d7a1fdc3fb07fa2a746ac8a4887fb0ff48f88837158a1ec45224ac586521ec48c88a1a87fb2b1441d8839141a26344a689c5148a11041848e2f22ee209441187eb00de0ff429d8d3ca2ef29144e2894d131a1d4c3b6918f0d9e08c4114901112fa147c05a807f0306221474d886d229b1a8436d50b794ae283c51c924b0f623e24403926687f71f448ae90b70fa23fe48db8ac5148626344a689c5148a213c34f8caf00de0fea85bca0f14aa42dc51c498988b644d41bb91a50dce1ca44c48e49153a46bc59f4e49845e1b3c6b2c7531e1526265268a5714721ec461e883a88b744d41bb845b22ee1c6c8a6925d1c8645d46f08989129227048a6922b1aca1694220844316be38f44468e491ebd497638d922b234a1ec441c883b037e49a28c5c94724ba09548c55269a456283c512839b139226444a88da717423cc43678203132e332c3a5874f0a4a1f7416a8ab915be1db456052139bc2368c9095267941e28e43d8824510720dbc2ef86e2a2ef44d41bb845b0e5245dc931842f1acb20ec6b283231b452be67848b1b0ea62be2931c25f0dce293452b87b1139226441b0883b107206fc2698b990cd61b8c35182e51f2145de1bb845b226a45dc635842f1acb20ec6d18d6507f23c2492fc753188d45de89a83772297295c5c98a38987b134c61e8da888b744d41bb845b0e36488c648ca4d14ae2e6c52a445b8fa21ca4915914d2452116c7219175229a16948a58d41078a32ba22dd229245644fc5124377a26a4694389845b0ef60ddc5368c910d9e08c411490110a3e149c03f8935220605c4078925f14f532465528a5d0e2a1dec8d28a3706460fe43678aa3144228dc1cd8c9086ef46948bb845b0ef61b3c11891350452404428f807f2206149c389881324c608c43bd82292022147c03f8527085e20ec41e87a70cbe1d2c2b891ff012e187407881a701a20ddc1ac5263949a242c527817101e2497e269925f01a146fe1949190a207) (ReplayFast.packedGroup 6 0x2b7c46a830f03193f0629c90309f4b150c5fa44838efe041479a42638906098c50f8a130dce270c72d89bd130a25140168c3292a7270c72d87e9005a309c4448adf16ca236455c830f036611ca131c0cb0e4e168424186970cbe0f143738c0d12a63cd47d28263206e402c1d08fc0a06f090c3e380aea017109c8d38f7f07c2324c1f1829b046a1f6c1ae4fc18d2e3bfc59d8d590cd629e4670866d1e2623ca670ca79094633847c7c5430d6d098e3738f8f04c53e961d089f18152029c4f884729f1f396c37389c31baa1a5c77f8b3b1867309c6194f75853601fa79ac77f0a3e18fc2aa49f18152029c213842f08ea27241f583e119260f8c14d817b228e366c47542639cb6270c6ea8b3b0d2e138413183a116ca274477f866d15722b7c047c407011e209a131c9d10d2e20dc05786db175e23bc26a84a51b92098c4f84e5b8ee23cd481849f193a2375459d8e9b094a101c6e4905704c248ca4a9c6e70d2e3bfc59d872b0fc227c44a98a35103a29e24a9c6e70d2e3bfc72d89529dff00f401d86e09cb737546138b650d2e260c4e18b3b15c5309e34b898313862cec41b80af0db600ec61349f193820e6c72d49538dce270c59d869709c228a44cc903713a20e6c79b86bb248a27c2241c0cb0e4e285c42f8a8f09061cb435186a1100a19b46d389529cdb10dc41d495394e226844ec896109c22244443895311e221b445b806500d2129c2e280d703ba0e842fc448387421b9c270896113b22684538848310761f1c5b2846712a5362e28f855488cf0c1c233495394e226844ec896115c618c4858864d8a82208a241c837037e38bc36e86db04862ebc4778d951d92135440580bb177219342e243b188160ec21e2c0cb0e4e1b9c85c8483078a2a244a98d8b181a391e2f48fc0981b1b9c2488c0d0209362e50c8a892172362c6838a55107a104c21391b11f162d640b9817b23122b461608ad09b1729cc54b883d10721f1c5c48965134a27746ea89831ad71fa47ba4953878a032c544848321721c9c42f89529ab33edc4c54953952e197c50c86e7159a254a619cb6515c5309e2b38ae38cda2ae43f48ade92a729cc4c189c31baa25944d289dd0fd2254c56f8b650cda2ae24c1c4a30ee21ada4a9ca7312ca277441b86db1d36128c3188c2691cf158c79143c58906032c85c86e70f76254c1e28839137a261446dc7bb211a22041bc8bcd0ace10dc0df808d119209342ed8982881b3ebc67d8c5b17c222044e18379057214fc0ca8e9a878b42e41d087bb066a17fc8468839048a22041e2881f11b6016c02c80a700ba029405489c51b1a11d4621820307d610344e48f6d06ae239c06983a902823bfa46dc3790ace08fc12282430f762ebc4668c430bb6236c40543c586f222043dd908d047e09141218839066a197c2ff83c5131227a21e2c567175e23342ed880b078a236e46d8069051e35aa1e2c3c3078a2f848d348db91ba233446d49538f76120c06590b90dce17fc4ec8a1712a646b4440908b06f2159c2138baf215623747c5828b0e7e35c4240850c92a7032c50b87bb09061c9c3738ae312a52c8e2a8810495c720e432f8acd8bd218f484c85ce92a7138453889a113b225843dd90b9107222048458e2f06f22ebc0df88ef1b2a202c7648a71151e002405d8bb922ce193631884a68907032c85c87e10dce120c40f864d13ba26944b28a89145e286477c821307361d4c0828acd14e62076109839b0d76126c77c8541129620743e2895308722b8a4a9c39b111a24643bb806520660c9c4a94ae39f6e1ddc48c891f111a222472b840108dd2076109839b0d76126c4a58e2f0db61b7441c883b0ace06fc5d78d4d1b2a2072566c6470bae20cc0698fa4922b070c0cb81e48c9b1eec24180cb0e4e1b9c41c865f0c9a191c30e87f9020a173c2eb85f11bd5193642d837905ca1eec41c88810ace00ec69490b90bfe245459d864d1382282c5148baf18a238bc2178bdf119a23746ca880b11b7236c004850d0e6e1cfc3b082de8c9b0b940df8567007630fc32689bd14262234046843517be2edc46480e500ee0932326cc3f05ca159c72d842f1df2084c3264ac585be1cfa48ad0b9122927c641c86db10762ebc23c88ef094924563dd896113b2285c5168a711ece169441c832716be19b442d888109aa3532241c0cb21721b9c2ff8915090627a45478a97234e287c5699133146a216c440919f078610dc61f8ef90ace19365d786bb0ebe233446e847905be143458244838dce032c48a8d29090627744d28965151228bc50c8599138610e47508f370806084c1a6819315be369c55c448389061b9c06587270f76220441c84c90cbe19324c4cc5b157e2c22326cb430b4217a431e90c30ff2070c0cb810503ca13ec0a285d08907032c3738d290c9a245485c84828c9b42e45448a2f143229cc2cc90d70806084c2df834c89071eec42d888110720b9432f81bf112e176c40581f30906189430c85051612276451683271d91120e4138c5b223d095e82a911b241504961d083a313e1036e3dd8a548197095c55180cb234a036c3c181250d9e297410183fb177a28da0d3c0f50bad036e12b80db0e36069c90d40db84ae069c54f8a990f521b9c510830d01b6120c12b81a7153e1ea4510830d0c9a297439484e10d3e2a8c4da89ed01961b9c8f783eb001e)) (q (ReplayFast.packedGroup 6 0x1f84373891d12e226c44f48a9714d629e47df885b11020de45ec84a117be1d848ba491da2ee24744edc9db231229945178bb11d4243ba48ed177066a2474319918123131d747828bb1139a10328c0c9830cbe451c57a89dd12ca29945ec8bb10576221445f821703ce43467b88930923b316c4138a6507d62f64101891c92a742e43f082a912a643444b889b113d22a5c5358a7914b62f642508bdf10b622041bc916985ca07a42b38e9b22d2375a868c2a92172097c3f085ff21a20aa47fdc3352172097c7fd8c2722ef29cc4e889590819309e6138f05176227342068a64984f18cc4c1875d104227744b28a6514aa2edc4428c2713862c6446588bf1cee085c19783d2a2eb0b940f48e9b175e45a66ca8eb892a7152c15490b904be17fc4a990d193b6434487788250d723c1435b8195067a14fc40585b913a2370a877c75d0ee220844ee896514ca29cc2508633171a2b7c7bcc87d1206012c7bc50d1945e28a44e08c2706f1276e62d882714ca29cc5178b1909420d0c2e4495380f2197c12f840f045624743128af52165247662d89dd134a25945328a7309421724069835f0702254a0efc7f903be43bc48e865f01962b8c0828f35228e01fc800921f1235077e48e81050cbe074c38f906d03be3efc53c8a6b0d2e2f6415d89e912e21cac3f08f3513b601fc2a181831aa941b68178e6b0c32147c3ed85d683bf43bc48e81d304be077c83650759d422eda836cae3020a197c79a914700fe487c32f906d20034004619506d8fc21b9c8684c33a0ea30cc00b4fdf9d722222571c01f20d9077e0e9891d020a197c79a914700fe487c32f91471b36041479a807f0e3e1b9c57187f320ea088438f91c903be430c2fe80f7161d2b8e4bf8035125e23ac05084a10d2e396c4e1866b0d7640c415d8ae298671f3c8e4491da1de197c065891d151e294c6198d9b1e3a310c7ef891a986718948bf491da1de197c065891d13a701f431e8b431b3648548949016923b43bc32f891d13a6296c6cd8f1d18863f7c4b949d3923a43bc0e989d300f2197c8ba861d218a05dc6199168a2eb197c6cd83170fc21b9c12f841f21a243ce10f829905a5274e32f8d9b062e1f84373822b1e3a274c81cc7f31af53c7630e90c502ee0054619d03923ad274e12f803f12fe00d447580a100863c744a9491d8c4a30ca2d5c971136229ac53c8a350d2e12845ec85c1041a16ac2d4886d1aae274c48e887b0b921ddc07190f2a2cf012c2774c338dce074c38f90ef1866276e53589db14f130ce1548c33169a293a619d1670d2e3bfc4e18b3b10461dc42508e831865459e5a68a4ca2772d3448550ef8ff243ba7dfca6b1f7e29e283bc51f1f051ffe0828f350ffe41da89bc69715820e5c5d587711b86023c41b8b98a26b3fdc28f874ea23b149c83a8f0306253fde7fb807ea1e7012c29e84ee9e6b167c79a4d0b881e0c5c68550ef8cbe1fcc7fa9182a1a324b401a80a111d625cc4bf839712a541de7bf91831a170a6c11582d283a71fe40e942639efe489a0e9c85f04c6074c6298a1d152a1eec6218a5901961b9c1e18a8d152a1eec5508dd50d2e27944d6866b0cda434421b8ab9119a342c717828e9a171d7439c41d381961c9c87781d28e9b1d341f28d0b0f9a1f3c8cd81791d7639aa685cd2120ee257a3a6c44d0896466c29287cd1a161d32877c1051c8d074e13181d3019643bc0658263143a2a345198aa10dce0e4c6ea8a7715421a5c4f289ad12da260c5c48dbea1df28745468a7714662a8434b89e5135a25b437383930cd6260c6ea8dbf8f462b5e21b8d6a83a7032c08287271c8e074a0fbc7c509ae1b6a0e9c26301962a343938a1d03ee074c8dd43d7889a112c8cd41d38b42120c8058ad70ce2074a0fbc1f70b3a120a0fbcaa114ee197c56b8a59230218cc31883f3085e1cac4f289ad12da2d9441d87c71baa222456f88d3157206e41eb81f707a92b5e7bf8ad715ea366c30c895f0a4a0a8c78183e702f236fa56bd14705362b5c7d883e712be18547c150d7a05e378a850c2992239098e3fc82629eb740bc88180fd21dd098e7ad8262a0173dfc8584f5b820a032c72387269c7f029c05484729b8318746cd81a70bae46f4879426390be098a6acc0151b8126162ad86da903b42c466690a0878b003c419426384c6032c1e28727103a29c45478a170fc2168424189a113b21cac1d08d071072294c3e287c70fd220f421384391572223447088b121620fac7bf8825104e28b43188775041e23e41a680e303b92076131881d143e284c4de8985128a20e43e287c7005a426441e49f18c6638fa40ec3a1078a032c39385a10906098c37389f1103a029405489d104e216947ad8838903b341c81b86971dfe2cec3f0881d14f2293c72d8dd51b4e20e441e87a7084e10e455c8adf0306333c03f829b1d76185c3a6481d8d2e3bfc59d872b107a402c6ea881c93e3032c1e2872704c627c46ac50b187c60f840b98f749ab31b9c68390370d2e3bfc59d85a10906356453c8a4f1cb6375441c8b89107a1e9c213843915722b7c0c18ccf00fe35ec75d829b02f62b5c4bf4d598dce1a5c77f8b3b0b42120c39587e12162375440e8d58a1631b9c2d084830fc2402e81b86971dfe2cec3958b89107a426440ed00b103a28d284cce5b1ad5098e42f8262a0af20ec3e38ab9111a) (ReplayFast.packedGroup 6 0x23dc5d38a9915221a5c510908b1a792e9e53d8aa51a0a2a44373871f174e29b269ecaa50c622a646828a910d2e433c24d85b91a821ae40f6828f0e721cf43de850c98672bd46cd89350546324c1f381cb02e6333c6194c27954a18946858b4d184e2972685caa51a0a208a629c29b07cd309e3219147199e309c14d87cd0f9e41c40bc83e6984f0a6c88e8d7b1f6224d2571c2f507c5276e2d28a3c8afb333c3e7857c927b356c405474d803604022d5c4a11d05166646688dd0a970b7c583448390fa459a156c7f30e95030e42f80c283bf42ac41d41d387da0e5c23640c383be030c62986e701961f840e9871f03be030c2a590db2172097c1568b8909a6320408480391cb6390459d82631312270c4408b77107a386457e823b084e06ec521837f011a2ae41c083a711b22b7c7f9859908060f7e0c789de855b2b4c53242638ee61ae409ac2b91049030e06181df2376074c38f80c301960ab431e840d03be120c1318a330c7a20f42e78e8b15422b043a986830e99030e06580c303be1b9c0e9871f0fc2298c4d089d912c2134c64081091c8220f45c48bad1c321f1c21381bb0e5e201440485b1110e2244370886d114e08ec57e81e91b7a2904097813506fe0d241d38a2c8187030c0ef883d07be0ab40e991a7081a20e43d385b704be1f8437385ff0d2e2cec77f8989181a16ac72d8b89107220f417489db1fad16ae31e85cf0bae03f466786831b81030e1ef82ad03be032c0e9840d04c61c7c31e84830dce16ac51a89e9136225c431e87e1107220f45c487c70b9e17b450384d319020e7421c85e10e5e030c4488e19025e01dc43645ab8e3e18f424185cf0bda20e441e82e90f4e10343f086e71712396c59d89890b563a8449e49898156029426984ec927b109c20685b70bfe42c41f58825104e1d4c6e181831fea01fa2d5c6971dfe109c12f89c113e6134c64081bb011a1cbc46c8135026642c401683eb13bd120e0828e2b1d8a333a131c43f04c50f7e0ef81d30906074c15681df07be1c7c5138a6b0d2e396c6068ea10c7a289c53589cd132a25542db825f0fc217fc5c48839107a1f1c2e785ed13f20e74201898887bf10fc2068263a05e402c7fb807f07be440c1318104855b077c06581d3055a2a3453b8aa10dce1c7c53486971712128458c89830d6e0aec4f289ad12da20e441e87c71ad50ab60ef80cb03a60ab42d547ff97e6201424e45ab8e3e42b4395871f04be1f8437386970ffe25c44d889e914d629e47df8a3509422f6410a820d0b56150c3bb8919123e355c7ef47ff8d2e1c7c12f87e10dce17fc72d89c3171220f43ff8b3b1dfe24f44e88a2913b73a84201839713132eac21c8dc312a702340c7907c927b2cec34b84a117b22ec474182bb213124761a085c48fff297c51389cd132a25547509098855b077c15687ff234e20f23ffc2ad03be032c3ff8d0714a51ffe3ff82ad03be074c38f86e7081a24f403f8183171220e441e87c7123a341c527491d8d2e12845ec80291cb62ec47418eff0ee634f448e493d85522e2441c883d0f8e341c48eca4f12a226444e490988fff0ab40ef81d309071c7c6838a4c881b167c24142ad83a610fc0ef8839107a1e9c213900b00f634320efc0cb03be2a3455082ad13122a52156c7f903be0ab432f87ff15c604148a3840c8fff077c1568aa10cbe296462a8d9b1e3a257c9128d7a855b077c550865f055a1fe48c18a33175644743128af52072257a156c7f9055a074a21fc7811a15103679a807f2002487c4af42ad8cbe1ffa0efc0cb03a61c7c12f86e70bfe077c85c82ad13b226848638a6315122a3c42d888106f20b942b38baf099a06fc44888cd11ba2cd458381f1049a10fc16f8765055e2092156c1df019642e40e9871f04be1b9c2ff840d136227a454b8a6b2266216c440837905ca159c5d784cd037e224446688dd166a2c1c0f8824d087e0b7c3b082ad0d71103648e81df019610340e947fd881e474a206d0b90ff2303438f86e70bfe254c73587fd127a1d747828be10f7610341bc8739078e272249ec71f14aa26ec61347fda05e1b9c881807f0ffa1d747d78be10406276a3fec5d701f629544dd87fd0602468c8288c7308d91ff60d3871f0fc21b9c49e82211262146c3fe85549cd71b9c38f8c0d12a61f842ff82a9062e39ac613875d1f5e2f8410183eb05a60a2c39c883706f1309e5328a2f0dce309a735c2a9045624f43ae8be113b70fac9058f0b22c124f6532825f1cc218f402a85d701a6134c5bb823b04fe0e041d3893c92a7197c3f085ff131229944a9902f1cd62bd430c8f7102e605e4498807f0a2e005c18a824f13b628bc7508c2792ca27742db913693b7097c11085d701a603ec02a827f07020e9c016893c92a726243f0831712a6276a4c4c65f0f7626224edca65145e25944ee82a90b6e17fc89b495380fa0aa432f825f081e08ac905916f1f020b4c06980fb07020a2c49e875d18b62afc39e493d93ba26944b291b11402396c5b29057037a24f248ec1df0196074c38f86e721b6032c0ef90b903a61c7c3738953123a276c4b889b113d22a5c5358a7914b63efc42d888106f22f642508bdf0ec245a24edd0b904be1f848bb89db066a45dc85c825f1ff63ebc5f08c5b0572309a7fdd177217229945ec8bb105763fea48ec1df019642e40e9871f04be)))) (q (q (ReplayFast.packedGroup 6 0x109c27a48db9596060c3a98a0513ca25b440f86e70bfe29dc34b86b709460e540718bb500662e9a27bc6e70186032c391841f129e1c9427089670c8213dc3e889eb0ea6097c46d8697171a016402f8067162e40c43f687eb1dfe1acc5ba820d05b2156c2c684791202230c56c888d049a0c9c566c38d086630ea46dc69711b513de06180cb0e46107c4a789670ea62b2c0c184f709c21b9c5668b8d8f622cec58b90311cc61fac35982150a722e32566c697103e1b9c2ff89e112d226a46068b172062391c10a8a75094625ac0358acd1b0513de5188da31292270427086e71a1628a42f48e4709ee3efa685c6970d7240c43f687eb0d66128c1598b8d8ab639324b3c64b129e107c06580c30e4a097c39186e7020a2ea485c8ec50fa2391c4f5883307d6236c3e88b3b1cc63bfc3598b751f620e743c98e8f1a162e3424d8c0b12ce46da4f5ca3113d628ba685cd0b14e53ec66858a0097531b9c06580c30e461c9412f841f129e192c0828ec51ab61a5c7238eff10660fac81f8fb10f622dd47318b73188641645d4896f03ee274e19089d29f6340045184dc1944a0e744fb4beb85363ec20ffc2f303fe09724f5cf4f17e214145f5464b818627ac54d864b152a1f4406587230e4a014420f86410bee310c1bc8a59084e3f5c1f0903f0b3620bc08285551b8213ea7ebc28b161927ae06580c30e4617dc7ef86e70e4a097c32590b911b61f44028841f1fae1d544f58c430b3640fc52a4fdf9fbe1d4c06580c30dce1c9412f864b21723f5c46d4f1d84a209fa325c41f0196030c3918f1d1536404c41786410f6204146ad903f0c95404e78e80c315361ec420f86411fbe2b2c3c5864b02e6378c338867523360a841f34fdfa3de107a78ed0131fbe032c06187230bee404c78e8ec50e4a01444a7841f0dce04146ad903f0f62406420e81e3034605540a683ad0212310c5128ffb147140663d8869705920b3459d8e6316ea1acc11d827f075a310c5128a3903ee135421a8afd12c5404e78e8ec5129e107c06580c30e4628c434b8c0d105e40066ad903f188e295a7fdc43512c53c76762894f083e030c78e88331fbf1d4c7ebc0cb01861c8c2fb872500a23efa7e3c0f91cd13efe3d886e70fd616144f5c6e70d2e1ec460689ea9f23310c5938a389e3b207c37385ff13c226a45188697072e35ac0c188330ea61ae481882151e3a295c21783ed0646310c6838b6507aa2d8c32f8157168629d278ec1e3030625a44f085ff02e606a406980f914ea128c5d38bb89ad72b2c4194c47885e0fb41918c46929f030c4a78a9b1ad6493420f87b11e3a032c06187252416030c54d8a950eaa1b9c09c4f358a9218626b5c94f01862a6c3d8841f01961c8c6b58b230c953c76209864a9d8b190420f4cd79b1635aa4bdc17319ae3fda4a7c41f0196030c391894f0bd239a472380fd1ad642e4606494f883e190406580c30e4a097c373897b21721f4446d894f082620ec8da91a31d07197c7e38f4e929f1f4485c88330ea6117435c82032416253c735d0b3003605ec75b497b81961b9c06187250e46107c4bd86411ad601ec1e28753164604e413bc41b2416438432f8d9b00f60f1420d835706ba09dc07881990efa186c3a282009647190403d83c500f220747fb8de305ea0a8c3388675202525ee37383b31b1635ac85c897b001e2c8c007859b00a217dc32084fb1b8220bc2aa4dc18a2e146c26f497b8c8220cc3a9897b06ad35ae3208acb020a35ac4194d8b8bee0ecc07b81e319b135ae320800f105e356e2cd8d8a9a7b20cc88c80f71595236e3e889e113522a4c46d88389a17236c5694c33845601fa617c99b21ad309e41287e91016101444281ed117e085a5f9c3410d752e9e0358acd922218e24e9c83b10160b940f98f9092c70e1c36f46138546080220fc0c310c50c0e4fb8b4d140d0ab653a8e9914f1030e42f830301860ab438f8a6d0cbe032c54886970c2630345d690a9238d0c0e061830314ba2a94065872715221a5c37383f3104e20943b98c0d1c8e29744da897513da17fc53d91c7083d0c0e065872701860ab45488697181a0c0a206cbab0c4a1742181caa51c8e19c433a90711442197c54886970dce29ec8e38bfb0bc213544e9840d06063dfc4b143039522260c5108aa3074226d44ba89ed146e40645d585bf0605274e5488697130626d44ba89ed1a0a1fa440580c10755258e20682a107ce3fdc30b81730af9184e338867520e218943098643228e15f468549378be224da20fc69710160cbc19889830c662edc47b841f15b233ec4b147478efe41da20fc49b0b72202c198832f15b10ab642f80c301962a445518aa513a60fac5f08a99055a446c5d3841f104e209431287531b3618640828dc10bae069c3d3874706a624d4100823b21190ab656687f9154a0fac5f08a991b362bd449a82a305592b366178aa493a7030c55280cb159a297478587531a0a2e9c08289d320d92e9e06580c315222a9452e8f0b0ee61dc41f98be112ea27b453d87e9176e23dc53d8697136a25d437385ff238e3d9c5958331065e144456c849b09aa121a566c0cb0186309c61980cb0186342c5528d05104a06542028ac1146e2e9c2db80cb01862a4434b897513da1b9c2ff8acd1b862fcc5364ba79a162a941e18a910d2e25d44f686e70bfe29ec3188bb71196) (q (ReplayFast.packedGroup 6 0x218442b911d038e393430e86230d16108427c848d0aee137a88ecf0b0ece2a7c5018a45184a28c2156c86114e20ab442b8a7aa22b14042449114a2230ab45385103872a1e8a726c10106b20d6c88d8e4c820303340cc8100a1f31bbc7d750ef945a1d54517406d8eaa01b2870c015123540e681c8a90a19f2a3c5359117215b2a743d88aa4a1532a2c3d88a90a13302748ed4ec59d8a281a2a9c5530f4942563e887a9153141f631e906d8bd6173a834c0172259415e2508a6ca07329ec53684a1219d313e74c8a7b189e29b2819c51f0c7e1862681cd0314b940668ec8e99179d34c600a8d309c93080c5eb4d03a46e295a0fdd25f0d6d010e0fd8042838f205c0e34ba594ca1eec5364aeba18e2a421ddca730f7629ea0e3c1c71a060eec54d8e4920661c6c5348a950f521b9c66243bb9c9246940e38a5901860eec5758ba4877739248d281c7018640643ea87d723360eec6cd861d0c3205dc0b6851f12be01fc1138d6ea033071c5508a5901860eec6cd8ac90c3a186428f8f0b0ea640621ddc1c7077540ce0e391ab0185032e07280caa03346f4680919a9c9339240e38a8d1a062a6c550876720273c2c52c500d95e628022b0c22f0ac10a7e20c829ea0070e34521500189ae30727c7cde50c3a3936166819b00fd2bae3c18e6b0d9e2bac1178de5083a066c30e41c7838e392642980c291a311b423782d7035a23426f4c53f1f1d25ae34b8a2c8bbb10a47a5429f8456482a0e3cd030dce0a7c0e3872909c2177454e8971136227a452d8a1f152e1ea434f83a1061a3acc3f68c1d211614f43ad855b0b1a2404481888d15be10b40c645dd8186340c14f81c712d61b9c40885dd21f2479a4b5c6e714ae283c8348a54891f15fc2bd848f0131071e0e3871b053e340c87d81c70e360a7c8d28d030186204464892431c9243c41c38af8853f030c42080c3038e0a7c726896b1bd139368d2809b1c9a3f7e3c38fd692d7030c0e3899b234a3f7c3a986c31bce190c30e912903360d744b54fdf8d9e1d243a58e4d0a3e149c1608d01228e18724cdc7d50a4a266c8a386189faf451c80186189f7f078c34a429f8186071c8d28e6b228e366c68190c50c32187428f900300fe05c44089201012e088c14f91ec9eef41b4735c22d1add34068e49111012d338634f8d008bbb2a4c52285dd1435266e292899a89e7379c73541c7838e2a3c34b80c309e629e452d89e9136225c46818a9d0e4a097c37385ff19c21694595881114920ca41c684291eee3ec6194900c9eef3c4c005849b17ea47dc8198ba69677255c33741c7818613cc681872504be1b9c2ff8811038d108e57382c30845071e0e381cf92c227645458a531bf229020e3c69716763dda0a9c1c7039e054a7bbcfb11eb6295c5618f769f6346e45e74f778d2e295c4e48fcd16c2209461390309eb7208c41383f31f993b8600a80171dc2246a5e7d0e7179e2912792c51f212913ce68187230c7a2d0c2f48f2503861a542798e469e4b18f48b9896698e7209463987370f523c2c52b4ec594f22ed451a4e8388a60f9404a45dd8d3e17724b3c9670c3939ae8808e4d8e9615c43674c2f8a4a30ba6edc3f31e160f4c3a98dda8bbb0e3c12283290bb9356e4c489cc984f14fc15c81951b8616e46134d31802e006448d4d0b8ec2262a67dcc5b19f62f843ae8faf005614fc1f5819505720f845db828b11ee1ce4792873c9a0721640614cd78dc20d9c4054c3b84920daa606ca4d20b22eb25d4c81114912c8e2288d21012d25ae7858ac11449192e00a80190c95259e89485d6892f149c24b464ba27625ca27bc8111479107e1f588271f3d09de3da80af05b21fb2065c0dd12d5030e06584f715221a5c0618a9f154626d44f6841f0e461384392825f0dce09dc54c87550f52192c5918a37159e2efc84687eb041a14e44b34b2395322a7c5488aa31646391c2488bbe96472a4434b8aa30bfe2c8c52e8a7b15222a7c54c87550d2e2a8c4da8975238e441c251849b138e202c68181ed06622cac698850c964711745488a9f15321d542098acf040639aa325ca990f521d5434b89b513da138437381051c8e29ec3258a37159e2efc84687eb041a128c4b3c7ed183a0c142ad858d1202230c4468f530499192e54c87a90c82259c1e2427789ee032c548869701862a8c4da89ed083e1c8c373864b0ea62b2c0c18277146e30347238a7b129e0c9c7bb4277883e032c061872309ee2a8c325878b15961d4c3208a910d2e2a7c3928cd716463d6c567820304ed27ae52e83ed22d5192e54f8641020a356c1e28a37241a391c53d8a91136a25d44f6881f0dce17fc3258a5d06460fb45de8d79206645ac06e894f12d61da403589110c722fd24e9c1af03b913de27b80cb01861c94391841f15161ec44d089d904be1b9c4f590b915122ea4516883911022b741bc8567037e176c4e98d40975319041bc842721562d644f7817315a60de432f842721563e2c5818618971b166c27d49eb8c822a2c3d88c4314a6192c3c58b411bc5192e32081051ab6410227bc4f7083e1904061864b15362a544f58bf092cf166c4b3855493d72a543d88e8292cf14147a7494f8d2e2c5c4b586b691b7169469a464b89ee030c54d87b1129e28cc325841f01961c8c5d48acb11b617a47348e471bd603cc2568b4312be197c621883f14b2) (ReplayFast.packedGroup 6 0x46dc3e8915123621a7c940c7570e6d3846312912d133e46dc8a88c372361267e5528a9d14d64a0454b44dd89ba118488089358f0e460a26ec51507ca42c480584c709ba13d40b98de70d02384226ec92d12e625f4050803511d6406449a44c78a4e366c8a385b52195123e91d85271b3618fc26389af133e123c26e528189a61bcc440527f9cae11ba867c85d02f2187431186250c7e451c7aa9159102e40e48678ec724fb465414d85b507cd40e636682cf0d913ef681c8fbd152149ee3e88b26a4f305e48e1527782f21872867ca8f1f7a433a93ace3114950e0e1908383068d0c4e189817907ca13d404a43138136027418952739d76451c8e15271953e1d9c548526f946e28d47f0cfe1145949b64b289a513ba23ca935c961134227644795269862a094c1434ca19942296a571cae307cd499e3ae8a2ea4c71d54641525f87060e24505525d9066155481f50efa1de28c236fc3830dbd041e0d18106a49b0b44212524b82e6379a868caf521a147be196886ca12743345484747854647bc84987cd002e05e41f387471efd47be3e782a121253a0e5918017221647ba038c07115492c063d285531601206640c83568cfb19f474152458f1e321a91bc07b00f21e8291ac07904622c4a916cf7f00fe05cc38e459d8b3a13f288ed11d153d464e1db922a8a2b1e1428f82f7248e30848c985150c4605ec924522b9efe3e041ac823101ee01fa913c7851fed47063c191c124471b3c08286caa43f2044522521b9d760a9a90cc431060a11ca8a6c4d522991c463888dfaa42b10c4764520782e60fa2902c80f148947fe19084350706425a8fbc3050fd947c67cf90e188a647ba653d0e123de34c4591cb2302f6329a8f7c17909ea47ba870c4512216114c00c90e0a3df026c33e8e830627149c1894b238fae0a8459185270ea1478e26a84a4a3bb20f441c84270f4e34828e8c0cb068944461908f669c6347445244cf3a22229ea0fdc1fb0ce633cc52e88610cbe4772679ce3119e607ec32f8d0723c547b638c8eb4a3c707ec339880f23b241ee1da8719204d33ce42e81fb0ce6197c430880f20f6478c6798a491d3229028f1caa523722a42718c1fb0ce628dc32f8cf31c61476e38d9026a0f7471454f4c41875a41ea46dc8db0cbe19cc8f1885d1881472e54887831531310632f86731882341c8ed91ca9883197c33986751a0e17d45528c41101e476440c80510d0e3e528f1ca5d10c247766058a56a3af005400c91d6a3b7300c536492f802a006400b892ea3af005c4bf51cd8f5229ca8e5cd0714f53e3e4e786d70bc9236e0fd81c7066a472c32088db0d2e1a7c5468a9522d6379463b8f8ea39707ec46d8aa103f61a7c54a869714b229dc4d689e512da472c54d87e90d461a8434b8e3d07da0c8c5d586312391472e0fd8a8d14b21dec42c8c471545337e2fb85a119bd47265db888515b222fc06e834706960e4c10c48db83f629dc46d8a58a377216454d51af81ca170a8d6c76b042a2c5a1d5c6ef07553d7e71e8f5e987b1bdc61e51318dea44c282dc5a720b542563f09094a12f0db408c8117212d3f967828fe496c715ac5b151178dfe445a1d5cf0507553aae0558eaaa35700648f1497b92f601fa188c83506213d1e0548f46930f3c144c345fb8d1217ea13bc6e904ed32a600c8ca89fb71d147ed5023848a408a017c2a3005d463e37589c2a2d31a8c8b44ee180323b8281bc6ef206d325e03e8c96a3171734902508b8d3e422a839d073029d3f9e37f8fe6a31317b47e3457d80f215f2591c7d7164533fe67f8af4a30305cc8ff51778646472a827c679209d377e1cd8ddea2db0f0c8b648e78a66239a802c09f20093c8e2998f229f0f17347c34d85891636122dac2d10b6945d656f8bb7157245a456c5173814e02a423a516b8f061b2a8b4c7b5048e1b728b3c7b50b7a1b728b0c7b3157120fe21b87c7107d1efe3df824b21d1452e05c8d1e83f721740fd4d038f061b2468186caa26f0fb460c512d95322a7c68e8a6ca24f42e4405511da24e1bd45105115905e334c0074fdd94ba28245f38a4a9efb310c52b4ddb84621b2a651cca30df61bcc50d4ca394ce1bd45084ca19492264c50f4bed845e482a176c5b117d90ab61148f7c83f70bb4407885710c207ec8a58a5c83f7071c0fd82ad10ae21846518ca123b2376c4038fc3179d376e2178c430f4e376a651d2232439328611783b51ef90ab640782ac98830c8c53d8c4114110ab6430885703f63f7488a82ad14623f0c51b42ad994210bc7e18969135227841568a449943071c635911d188240cc40c91d914123c2c3a986c90d96088c116914700fe404430e81e322b2328c8478ca0a23b25644e8899914f628a451e917d05593f7642b8fdd222b25444e4899114ba289451c9019886a0ab27eec86110ae3f7484a8c4324393f7654f8a45204a0de45494c4181c60e546204e4d845e2c3a681d159189f0bdc2b8874e83f707ec176c857154a218417642ad87061e8a0fdc1fb10c2215c54890a903bd07ee43081fb10ae340a0fdc80f0d2e3934156886110ae313c54f8a4523e6299c1f9832909421bb40fd8fdc9c9b203c72685f510c2071c42b901900a210842fdc68b222a140a210c6190c3a108484785faa0331a5c80c45fb8bea01442fd86930a052f9e194838b17cd393640788190bea))) (q (q (ReplayFast.packedGroup 6 0x409a5c2ca8f146a3be450f4b81a0262a825a5c70914c51bfe37f8a8c95eb2a745fb8a1e939f1d543f5499f952a2a343ae8aa0925b1c0c3828a108ea345bc20782c107cd1cd655e89ce8cf719ec3ea8c2e8d0f005400c803e8cfb2c8c33e892d1b9e05ec34345dd8bba403a349ce2b0ea11a2e1da87fc8d0f19ec5a5468194ae34945224615886a29222fdd21b07d114565168a41070a27fa0fdc1fb14e9137614d87810e950a567d78294898f299c3d58a64891f35f454842f5852e0f9a177c7ab1e9d0a566bf8a6484bb027c04e8e4b0c3107ee3d58a72833f12e481f402f90ae00ba083c07d0c7e378a056d1df07c20fa41649264805f205401781fa80e31854503402f90c2041c056880f005e01c488e8153884e46da038c85d00e2054c0cf8f7f0f4a01e45f59142833f18fc28f9217038a118417a875080e314540a98787228e3fdc1508745242e1182017c80f015a041c017829507d6104c7bf8071224a18fc0388b810a3e3e8c83b8497247500be40780ad020e00bc2fa871710ba067c177848f0b3612e4281805304ba4472247cf7f22e21e82177c6cb0d9208a411884b9245909763e88717232601ec31f84b9165a42720e8c69f0e71067e28a900a82572a945478a9d143e01b454b40ad820e00bc390880f076a41ec42e812b084e067c0e891b7015907468db8aa4833f054c0cf82fd05de0be417a82810ea208ac28f87a4833f118433a817924ee49f47eb4153a202465423091470cea378a095c107005e41ec1da880f0256054c0cf80ad953e2a4454c86e90159067e42e907b04b9054e2fa907b0e42217493a900b00fa18fc2cd851f1bc64314923865f0aa213e42648ab3238e1782095d07b10ba49d45528435236e2174552900b00fa18fc6f1865f2389041e0178107084e203c0a9819f0256074442e8313236e42fa0e8c02f020e203c0cf812b02a6109c42e8313217e47140e8848f10762b046d1448f8ea6440222cd0191461074632f8461013a1f7493b8625228e0a6c41187530e95067e0a9880f020e109c42e819f049d054e4078107084e07442108153236d10865258a371e9228820a9c42702a644043c39147107a197c6f14313949228d450f925f214d0746017880f020e109c09581d1236e093e5258e11146d07460838427101e00bc09581d122021e1c6f3914702e6187432f883d22890746083880f02a7118433a8fdf232a451c93c412b8bea01441dc815308c2027c09541278dea2fda083c107101e049c42e8cf324ea07445528a371412100c4cf41d1824e21744078107033f49d41278615086a0e147f04127824e026c04f880f020e00bc42e9275025601c485f8435238a197c8db82a107c20a840cf863f091d067e1f28d9b012e3f3c6888d20825717d4390805107723afc3498f94824f00bc095885d101e041c2fa819f0fb2049c65486710b2a0f940e8923b06260f8c1f08915052e451c34a4313a21241ac34a862504ba0bee4118aa484bb49ec93a424f886a433a0e8c59509b2392c22c419f90ba041c0cf8ca90ce214941f281d12476324c27a91991f0507463388d9b098e18fc858412b901e041c017885d24ea04ac12d8071217e10d48db819f195219c41f281d119260a8c7e7820083a31654338923b09b21cd466e412b8e4201441dc85fb20ca10846b4825c820f00bc2fa871710ba04ac083805303a2027c75f868b0d0a2bd45c241d1820e04ac42e802f0e2e0744407825b024e309433883e50d010746095880f05f5041e095802f0e2e203c0e8809b0252093c0bd80d1020e2b8a127c09b013e0c4c04b824f04464432189c4af2072451c7b8865f238a45120e8c02f101e04ac42e871705f6049c612867107ca074426e8223246e0c4c3668c9f0972495403f44dd98de0742189d237249907460e884af0131049e33a817907ca049c0ea868d23850bee0cf8c250ce213720cfc675062504ae42e802f0e2e04ac0cf8687013e0bec5c2801d02f62b8c75d83e9084a01ec8a3852b24952e166a5829d07c20fa47e78173249a1b2a17dc09f0542492417d91a1170a352a8d0d1a11925352e6a584af012d46867e7910c8d0f203c12d871710ba067c343867107ca1a0426ec52509ba190c7de91468d031a0493991a1095e12e43639207013146868d086cca4e746843654681a4e61b3436492370d0149ce25784b901323f3c3659207a4aa1e827e7c997240e1a02343cdcf20e23d2c6ac8fcf086a429a0cfc17924e504ae40787170bea01441dc928501363e5434383e50256067a942d06504ba088c64f8d39051100be430802ea5070a2c17f524b87ba188214ac3e307c205cc0bd8ad1052949261508b82a33305cc9265143859e450a15fc4351a35047618c82bf023908de1678236a243451c7b84f559eaa1872867d199146940f657a829d05263dc404b4c25a0e23d2c7518c251b9d00be40a802f03f5236e5298a5d14ae3a6452d41fb91b607ea7dec29b1bce1d3a017c02f0cbe203c8e2903c9c230e145044b2da0721b242a4807e933f0c84596461594063a644ff44dd9b362bd4924924b0c3500be42e90cf101e137493a802f24f63ef2017c02f0c7e451c14d848f038a11848ca927d1fb626ba247d0b11eaa16d430a874e805f2bd430c90c51bc6123c00b802f1ede0b3489044dd90ba433c40784dd1c2218648968505133e) (ReplayFast.packedGroup 6 0xf401c8f6499db0a3c39e4b4b81a63db2382cb4b15361c145454b4b99da39cc50e456d899e15b237fc6ff15362a2c3818a668dff2d2c37f8a689afb29a42508a8c9a030ca467fc3f320cd2d2e37e8b4a995b2a5c34f90fe965b027c30e861902e631a459643678bca0d9c3704ca7a29a3ec2644c4d509ae2aac57e85e287a30fbc23682ab07a1319e71f8c3115be0fbc2364c638f6a02ba614c03918c5249e436892698273c2c5274bcf979e295a555c5b110120e345559096970320445214b799022288a564c7ed0e720c0494147fb94ce2ec4545468794ea3b9452f416d90b205b22eec8110bb919f6180847485d71fec175428380a20a0a18ac79d087909661d6805124d1079618a825882db19cc0b68b430bd207940668e6883cb0794339863d0c32147c406816d1c86214c5a18d9b1592391c248867d21c2204442091bd0ea62e048188b788cfb19f48d5919a8cfb026c3eb867d0d0d2de60e78a8e92cf014475f47058e0a286a4afca8f1b92287a0bec07f1afa05f2426c5b520511f2e5bd8a8e8d0f026c591817c8d0344bc7f7467d80f601e44d787a50a4e479233dc71b209907960b6863d0ce617a45a18e4310a618643cd867b18d2041404e85950aee1a54280819703ca0514734467b9c8e05b22e8c2290d9d153e22887ca85931c6c81c429d952e1a6454741a780a613f20bbc5f10ba105b642c863d10860b240e381a7053a20342a7816d02ed153e14e8843059240cc31e8ac9101a069c4298aa11686366c52c919b0fae35946804177901a069c4298aa115360b2452c91b9151905b66cd86190c3a147c0b6817700fe379c66e895e8593069c14e880d164619ec0e1d0e12335069e42c829d108618f46cd8b43034e070c16481c70a9e18f4164829d1022210c30c851f1b362b245a189670d021f5c33e4681853a18f456488431b36214c4068015240119f66808de70d8e05c463342c9853a210c30c851f21ae402c3c3884c8387069c14e88430c7a366c5a181c3038e0b242a7cfd702ee1e1c66e80948593210c0e181c7053a069c31e86191592214c5a191291cd217b416487d70e823e7c8078dcf1d461b2c1ce820316350b26421863d0c32070c5a191291cd217b4429829d1592147c6cd85b70bfe0b2418e8d5b0a9e005400b900f1b9e3a8c0108e3d18523c241ce92528a9f0c7468087531e1625445268a5713ee37044088d6914710b2652d8a0717ce2ea20e1c80d10860a740d3863d1b362b245a190d7164633fc0bc8e8318e60a6c3c3892f11d602841b0874b063a1e9c2698e4119121b8c8a68c3d15fa153c2ae8cad1eed069e14e863d1592210c30c851f0b46366c4298b43101a2aa40d3809b035643847eb817703860aa404a869503ce0a642f68d5b05920cd411288111082080487590530e9608ec12f87530cfa073c34b86b9015e2ddc77f82170ad222ec44687b505d21a0233eca6b16f22a3a164c843053a18f456486190a3e168c5a181a703861a542f68d9b235238a20d3c843053a18f46cd91a9101a2aa456482c91cc2069c6f18b231d0631cc4978ea3004223ac050838d1ad10b26421863d0592378c14e42c9901a1c8c14e88430c7a366c564885321ae2c8c6bf8cff1d0619f46538c73053635d449786871dc223ac050802105c61a5c1c38c13159e3564101828323563f5416484950f660f8421390969bc7366c8d489669adf08c46b74d7f90860a7486b8b230cf635f48f842ed85da202a6bec6470f164962175c2eb0e95324665486f70df21dec75a8a1098e720447a544f1834630ba18ec6f10dee299a14ec80d053a29a454a8d1d23750a76421863d0c321414429880d053a13c4730885906391cd653186f717310c7685e8c910e6a25944ee8a931bf20c7239ad0bd19221a7c639875714062f9c18e44f190b2210c429829d0c7a186428285b70bfe43ec64887350bda13c46be8a6720fe289a278cc9121f627745498a2f20a2070478484f10eda48ba6becc9121f61a7c37b84f118e63ff43b187651ab60e5c91747358c7a39a48c585ce853b210c31e86190a0a214c42c90bd053a299c532869f0f524a0214ec8590e6a3984406829d12ca2774549905114021bdc18e8d6989a6044c4358e911b52201440485b10f661b845798aab88662af218ec81124850a7642988590e6a398485e880d0b6e17fc14e88110552490c82989410dee356c5558caf104a209c50187631b86064c18e4aab880e2aac6e1853f0a76389a555c69f1dfe208c61b876314062edc269886b0dc20924176429d9086214c42c87351cc242f45a1817302f205ec31e8619101a16dc2ff912124c201fc2eb852f0a2e034c408924320a6250437b8d5b053a32bc412882714061d946e1831d831e01ca14ec3eb080a101c14e8dc306391cd64068811155635a49218d7d12ca27745328a93145e100c190834701a63d4c73485ed201a280461e811320561ecc74887349afb35a46be8a67227e289a6bec80d108618f45a1861902f220446b4885302e605ec2db85ff1afa0aa4555924321e22b045d58403227e0c843b1917323d625a472a4d7da242109403f8517053a43445cd80209ad3214c42c90fa9a970c5c115828899bb089c3654ca98dd61bdc5314c2f968e01fc41982cd0d950f761ee8b031065309618b8289059e200a14ec017053a442c1f04beb8766)) (q (ReplayFast.packedGroup 6 0x39c05d80b910161cc482d498d8b8215046c1898d15b133ee00480b920b639fc656c5630a1d326e8d2907c993317ac734428d851a0f4a645d1c718e3003458841c587ce0f840e581c498b7109c1f08c379b1e45b48e74c279a3629225edcd0515492f3e53e8a850eba29fa5c0cf5d0b8a2cee53584a1151d2cb651e8c9b06e12c8e21a8a3e9623169464544d1848a134456ac7b30dc52b3675d8fab07c52b268a88a310dbe2912563d1d300fd024e3b48092957f00bc54349a5846201fa4cdc4cd09a22aea159cb170fda272c159826123e9264677b86a50ee9263674e83251c421dd2498ce490b8923ee03f8b47190d213e00680c2908b3d9467947a1844209441424673873a0c9c79745f39f5e083461f869918b62f846f4833d0816202c44285b31b85159605d819115a9055683d81550a971c5c1dbc5ef20110556407854b00ae03f41db85f3205a05522a5ca6d1496288492888051f950f962d38a8687a31bcc6b443ab86b23e0407e82cf00fd0d9e2018d48859306c40d7836c838f156439b416d94f6415c54840ad9afa29da006c8570ce600344cd80ad10a62a840b68a591022291c214832906cd070e1c58a0482db02b40068b23038502b60068673133602b20adc595193102b640880ac817f006483440ad90a6216400683ab017e02b454e40bf82da216442983ab0bfe19cc0e3872b106a0f4405f8a39131a25344e28a3d13b60fcc3788f0b1c7a3d7c1a887e90ea61d9c47b8a4102b6201c198832f16562b6428884d50d921244243415b9226232c454880b0d421a8c56c8d1f1b9636b40ad8b3a817f0b2405f832907c902fe1c6854b07e610a471e8c7117b6023c1e983d503e202fc468454b85920f964a88991139209721e8ca4914f227a44b889b114b61bc42d28429071a0ca47898f2b06da092c1248119022e3b247018aa7103601bc8a683d1079315047d243ab82da2c8c74190e11f3e475c00c80151e9623ac050803504ba0082179c63115bd09760e0825c801b003454a88591536214c1798aa0830b06b40c28db886cf19cc67f425d8de20e341a8825c85271d8c3b288848087006400a801712610036006804302da216440f88110525010e006804306ce2044801436782da29cc42c8a930de227744d2896503820d4412e8b8086a31db4794425d8fd216944428ac91dce201c26a83668087216412e816d001a152c2ab83c90b4a0d44021921e86a3189431f8351228d010e42c869f02da00342ab83c91ece0c845188f7b0fd225a44d489e10b4a027402188350bfe2b1c42283e50c620eac1148565104a1d4c91145658b4a0fac202835d110a2edc0698ee71226171426a8e091fd619ba1d5c63112d226a44f0881f22122aa4545912520622c5c24d83ab184d0f9640f87a11d8d09760b6800d10b2152c2ab83c916aa1d5c408825d109e480a12ec0430a960274006816d186e189456388450eae2094201867304ba21642ab83c91afe2d541f581c10786207c2ff83e50aca213e2708eab10831bc474f4565a1da08a45888357234a1ca42b2923721650f965aa8aa90f520f9460e43c992b229d455687570f522e6c1e44351903e170c0698c371046209c884840306a228c23d0cbab0b86209c51880d307d6059a2daceab18ad153e0ee84728a9721640b6800d008619cc2ff854f08a605e42a5454f8786475c00a8019002e31cc01080a1006a24c434f86f10f521b6c0e083e48a973d5431f861c801b21644298a9d152e1ea4378869f136225c44f4816d14f217fc2d286db09ae135436e854b14b6329c006454b953a2a5c3d4869f0de205b47258a790db626c44b885ff07862ea41f2c69f0dba135426b85a510163b9c46788fb0a95090618682411b7211ca179c7570ce630dc55f8ce0815b295c8f980ac859325644e88a4f1bf228f2056c67314ae340452240439022214c42c80ad152a2a8454d8757202602b44208451152a21644298aa10d3e27942ff8043155233ec54640ad82da214c42c80ad05273e5465682931472213c78542938b4a2d5414989dd152637e452a42938d3e2f3c68e87570de22cb2056c8410592010e228867310a60f9442c80ad05e60f8402192230b6a0b4479a87a0808719cc021854f224102b6228867310a60f9404f82930a9e44848a38097207a08a4056454f859a153a564c5a51ece1a843518d9b01122b32164c2c902da21644298f950b4a19cc22883e5221242e45548b5515922a2c5448b9b165b1ea459583c8959342e422886b904060a4c17990b507c10a4e22886730136027c88680972242153c1499148859305b442c88531f2a11443398a97153a438c87d86f115ba08ec564871b165a18948a38bf509220b22564ca97153a1ea4378869f22122b227cac95914f229cc5568a750eae2e6c3d487eb20023aaa7bbc79110053dc68e885c09ebf38f485b8f5e9c531ed47144f4f840644da1e8c32906da045c4388d9b115e058c1e84e93952e2a7437890e89b3722145db886d1b36045c7494ee582c60f62712c3a7204d0f2675587ea801b202c198832f1c4a0cc41978869001a231447f8b07051a0f24840824c9dc308bc88a920a9d6b0b041534e73845e0ecc1ab4e4b86161d6c3f64e479cc62d543f687eb1e2a30c2714c24b015d38463aa87af17ed378e101826c9b83046c4ab4d9b911a2b6408b89569aff) (ReplayFast.packedGroup 6 0x6400a82e312fe00344eb8db92336061c6ac86f91ec63d740c8862910460af405088eb0b4e17042a08889123e2edc47b88a9110a23c43548035078631cc799847b1dce129c6a0877509a2143a171c8531f3e09966398361030e36e413283eb05c6100c1018c151b9d0b8e0c38d59048a36e48cd838f0df209b41868859017d09960c38d591b72466c639800d13ae006400b801511d6028401a8827104a18b4317885900422c940ce876f21021ed47568bb6833b09141c786f90dba201c1b7836b03761a843718e2f187a044c08b8ec915b2393c70b41878b3241c46398187033a3a54125859920e2006400b801504ca00344eb88eb006a3d4c592888d1c8a3c7a0c3c017003200540c3897f05c634c42cc9071001a275c6e7822f083e3d2c5908ea30b5a044c61c8b6d125d107e2cc881120e109962cc90711b72466c00c8017002a0992171c59920e236e48cd8019002e005434b82e304cb0e3413242e38b3241c400689d7002e006400a877d1f3e36e48cd82e30b5a02844128405033a023c47588230c5a221445f8c7304be0c6e40586eb130d0b8e0ce8db923361df47cf859920e200344eb808f002a005c00c82e304be23ac05080350ee23edc3ae8767110a2edc56f88d70dd61a5c18d882118e6107c1958c3a883f1a5c49188bf042e16cc35d880b065a2b6423c847b0dc21b6c305824b0ad61f2218dc46d061e16f416e86dc85c723ac0508035072e0b8c4478bab08062b04047862d068a3b4c44281f5841a16cc40541b585960c6a0c3c59920e200344eb8019002e00540c386291e3d061e2cc90710032005c00a82650032005400b818712160ca42cc9071001a275c6dc919b071a17742d3819d11d6028401a880b0b82192c306860b08fe3494282853303ea1a5c34f8d3b1a62010c15487832021061e6dc919b071a17742cc9071001a275c2d3825f0032005c00a80a1006a0f0c39882e3065a0cac2e180d30b82107c306860b1236061c23d84a11dce21c456c88ad113e21ec0b080e7009e07640da813e8e6300643988dcf0bba1664838800d13ae169c00b80150b86034c20f891b193a25cc209911917f23a8a64ec5a71df5107e6e7822f1eda107c1ae47318e622eac7cf4731903e166483883c31b72466c1c685dd001a275c2d3819d0032005c00a88eb014200d46bb85c11016182c23f86a30d2e223c29987312391177600b8019002a17744b9877d8b32214c83847318b8606442e088eb014200d44728bb705c63a546c1880b03ea11fc56c45dd8b3241c400689d70b4e006400b801511d6028401a8f5d0b821fa45a68823104e31cc15e8541176e221445488f71e6611ec2b18ee70a1e1cc4405419d884e1664838800d0032005c00a8e4912e63ca42ee8dcf0032005c00a8c9d16b21df40bf819d13dd3ca62cc907118e610c4219859920e231cc00c8017002a0b8c6dc919b072e00344eb85ad11d6028401a880b0d421a8c5928ab910d2045c7c74e498b3241c42ee859920e2109c63984310866392264ec017002a373c2fd817f00f2104464e4e499b72466c2cc907118e60e3400689d70b5a005c00c801511d6028401a8b25111a39241f58405080e0f8c5db81571d0718b430785371045392600a801700321664838800d13ae39146e788eb0142209c412862f0c5a1d4c5db81c10ee602fc5ce8d309c8b23ac0508bab05c6100c560862f0c5a0d1415d8bb68b33097c00c8017002a23ac05080351c0e35d42cc8f9f1c92010c7418427085e10e421b8435121625f41bf8381075a0e9c7518dcf1756100c5608da71d1e150c4468ab911aa237474f87e11e2e3c940328e449e4b24242a18bb70c6a0aec61a4f178b5a198c30885e10902143a74fc8350032005c00a80210fba302c3d88b411f413a0e00b8019002a20ec74187b100413a0e00c8017002a00d405088eb1b72466c2cc8f9f1d8e20f432f88351d06117c74f8b5b13ad3b1e1cb87a29d3f39240218dcf087e460a741ce831b7220d44094e838b323e7c00c8017002a23ac05080351c0e35d41bf8381074e1e8c6e74e4986f216647cf825f0032005c00a88eb014200d47038d75084e10e421b843512fa0dfc1c083ad074e3a8c6e78403158244fc6d387630eca22345db88d51c8b076c4ef4599906a006400b801510be0084722842f12161f743d888390cc623f42cc8b410085391600b80150032217c78b4e1d8b421c7c2804dcb964a1bc42d68bad09a630e43328afc9b73215c838880f1e9610d400b80150032218478b4d9b86de0dc4196832b2429363e7e588051d9535fe3318ab29afb03e40f1814c9ad3168427d4d618cc6302a1a7c5e91c8908ce00c8015002e25f44eb8e071aea2d6c41c84270f4e0dfc68d87b1017e1dec3a48d850a5237ec367807b0e2a05fc119834f07c5352603c829b2039346e3c38ff49a0b16bc70e4599802a005c00c88eb006a10d421c843712fa203c8cd86f10d3e20e43358e4b0dba45342cc8ab896830034838842717060a6c5a0807f0a3e3c9484e4b41801a41c4213807b02e62d047aa4afd822e2bf437186e10f6a3582680c5ed1b5533fe07085c293230fac7b1498d93aa00344f6433f8b4e3d8c41185c1057a06442a08bb710ee01ac44f88f5124233fc68080e7067e26344c8880a9a03002405d8efb094d33fe2d385c10a8212842498775131a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462c8438179019a0e0c73083b506a61ff47bf9261096e12c43388055012a2e2c00a4383805e217464c800d07d6034c4079275070649ba78fc435146d3c0603d845d07890be60d182cd06a6107212dc2f904b53bb651b8da3164d01c60388a089d831dbc7764e4f9462393c51645098a1240ea756c5ad150d3a8e2178a509d3f034404a412394ba0c8c51b4041824601021f2c3e514f5393e5138e971451238e2b1828f11a6238c046866911cd392638992449c8b28643ae8a169c3b1a8c40581f30dc1381e50d8a0f0c1228621fec3b307f937be8658d490af636126e7c319100535d607b83a906b103c607880948cf31e646ed46778cee19e24d2c9a506ad19e633c80149ab32234278c8d513bd055652e86a90e5635d40aa83350d9212f46e78aa51ab2191c6f784f11bc9373e365820302aa288452e8393163505562db8dcf0d921b2c25e84b5045a088c03f809501e6174c312865b02aa2a926e7ca5d0d521cac6bac75323963c245524d598d921b2c62789971a9f36142bd874a81d704fc0a080b701d51f3e3e687cf002934c6019834900ee0d3419384011db9261637487b3130a1faa00bcfe90fd2005a050c09d014134365158fa714511266434849915bd30d62018c34889f112c7a6415594f6055422742b38dd246b43b582b2841308241f14ca5946e368c6c8446187ce0f840e58460993b114c228801498e717ac5a085d31b5630f6079809498770a8c1f34beb8f8e110441d4b6d8d42353a5a0d01520c5275e36586c9046212f403f497f81fa194c2e9497d859e08d2497c92f14f925ce7828960925f1bf454040998f562a6a04bca7d14fe271c5404095812a026404b8014924f198c61649238c5229ea48dcc6d14f5242e53d8629150d23f653b8629150523ae55c8e5b15bd207629d8c568efb29c437e8a748e6329147e88a1a8bbb03f403f44578bd236ca1e0c5f700a23872179c0fb05c717b4729426590d2365423c85c484671c6c5f541878e362dfa0becd911495041e3f284748187115c00a40bfa39a29d2050c09f08c1011636385d8808715442e7403f8b9e174c2a887da806b298c3aa8a648043329453840198c621d8c411401786a22b7a00ac1871ab236e48cd8019002e005447580350df209948388045085e10e421b890b007e364447e80bf0cd62e4448380a112e6217c01087dd1d66049c5a0853d008633142c640a184ca41c402284370872006400b801511d600d421780bf0cd62ae446e88cd1b72466c0c38d590df200fc6c8914d1c5e0284021869f160e0a3c1588022814336e48cd8019002a005c022842704ca41c4217890b014200d40c38d590df200fc717914d086e10e447580bf0cd62ae443485b111c2197c6c888fd0e563a7c8c181070fc20aa48058dcf17562b042b285431a5e1dd205fc03f04ca20e4838403f8032005400b85dd008a0994838842f121610dc21c8db9233623ac01a87c50f761ec441b8ab9008602fc46e803f13ae08cc38385ad12361a5c40580c110be3c5c72d8f9e807f35d400c8015002e17744be8045084e381c1329071085e242c3dd80430f4e1ec405f84dd1706061c1bf8db9007e343403d9181201620748588acd1eaa0f040d086830299011600c8015002e36e41329071008a00fc59f883b017e0bcc5ad88fd018605f436a84d31ece24bc171897e82fb09946dc8015002e00648388b3f107a20ec5b282f316b623f406187c711d600d43368ab9017e011401f80a102fa24bc2d082e31d7e25fc2fb8f671eca3a8c35186a1021a21a20bec26520e236e48cd81871ab20e8437c883b0f8e2d9400c8017002a00d4475883d167e19b444388b706f2010c5ad88fd111a197c01f80a11c0e192c751873112fe2d0c31e8e610bda18646e78d7d0a3e1e8c0be89728e630e847898e5903ba2edc183847285e7005c00c80150e6225fc6dc919b030e356437c826520e220ec17986d91012201c2ee87c7167e02fc5b2883d06f20114475803f014200d45ad866d1eca23f455c88870182030c46e88a71a9a046c325892f0b4213f4248885f17ea121c7cf86310a211cc66dc919b030e356437c826520e220ec17986d91012006400a80170bba1f1c41e8b3f017e2d9402288eb007e00d45ad866d0bca23f444380c10186229c08d82e3125e192e024872e85e7201c6dc919b04ca41c400c8015002e061c6ac86f9167e02fc022803f0dc20bcc4bf8b5b09a623f449780c305c50bce6dc919b100e061c6ac86f90742099483886e10032005400b883b0f8e2cfc05f8b65107a0114475803f014200d47898b5b09a619b447e892f1572030c2d084fd10be12447cf8bf508ce0bca2eecdb92336061c6ac83a10df209948388245086a0dc478088071566177c370459997121f142b386e28acb201c192832710da353444887c70db9134640488050df2301c41b919085c717a47604265801a275c2d68019002e00546dc919b05c6246c34b88531f3e202c41a81871ab2028401a826521f237245b08c730d2e1be41c78245180e0cb4195894b16ee15a423c89270f91099600c8017002a36e48cd82e312361a5c00689d710a63e7c40581871ab2375437c88eb014200d410384d104ca25fa268c6291eba260c2e0849b0d6a1594414441f8f52049a171c0170032005478f801700320054171897f001a275c314913b002e) (q (ReplayFast.packedGroup 6 0x2b4c1bc8e9b11013e9685c8eff16523ec43ae8fa521162a22660c62f19813f2e18784729f631dc43b18a88867f18a419f4fab865638823aec75d15121dcc936475d8eca1d749354fa58eba1dcc4ee88f286d319b41b44fa394e61d745384fa194ca1d745314f9f9f423e7c50f4fa19c8a3e7e1d08389133e203c6134f95a4ce28b20e4ca010eba27fa067c0cf0392006a067c0cf039200724a9d18f12a5120e03485430a7610ec6b3848289df128438188050d762ec41098215041a355c43d8bb70a8614f42e484ef01c6012a7c7ca25034a296451c8c6b23d13d563e28b3899770c841c3840b881632ec4134669886a3b1a1b1c66906c50cf634b880b16c20cf44124edf977217046c18ede9e9b40542ec4f498d96275c11882290d853bce0ec84729ddf1c3462b4eed95de201c6034b7f8e2e2dfa0d2c861101e295c42b81a514b93b663318c028daf201c36b836e8933083424c8e9c9da337a4699456b8ad60b7444641618a3a02d2044c5a70c1a182c67d81610112143a746c22d18f539b63198cfe9cd3034c74f464d8c6219345fa4e658fd200645db8ad71e7a20ea4a9c95311e513c60c784f091e7396c8c788f29c531dac1ff82151d4e2b3a63fc43918fd38463dc8e6c867f0cfc7ae493d864e03741a44499900a202449e443b9b2e1ae435b820d09310a366f389d682d30ca44368869112210ec1464041808205a474f4d9b8bda174c6d580ee84830e241204d239dfe45d257ec11915f92d8e6bc8b62856701a41594aab8b5e2aaa686c835238930d64038ed0930b1a5c4c24c21801a3082380c7011c21273e37e89ce85e30e5461a42eb85e20baa648cc91063905fe37491ac81eb1ba4714409581ea02520b7c16f012905a60b4809482eb05d404a40ef81de0252076c0ed012905ee0bd8094819b033404a40b5816a025200ec01d02fd060600e81808037006c0bf49b1873e3bca0a6c78301e62a840a68a0702062a142d6877b153a1bc46f38753164a348c524839117f2044c61c86650bca29ac503811313d226c44b881831a1a366c53c86d91c8d348e3c1877b153a040c5428d6110222a92686c65308ad05363c18103150a03cc550877b0f0e05346f34b3381f2194c599414d83c6060c3a9920f153a3584552814d17512ad60288ab4829b1bc45928a790b5a27a44d88971071a25ec72387b5112221fc0a68d0d1eca1b646cd4d0d964a16b42ef8afd0d42335a0a6c38d0de229e409689e912e22fec6018fd30bc2042402685f7099232245fe8a1f00a23a34732814c92f719942a5c11917f503ce08187830ef61d4c02280f310ae152c4bd4ca392362a1a2a5cac11a1903ce1b38719008a040c3c38de70f061dec3a986530bd61b0c2e9803f101e215c0d18c3b12f603cc8e28663158228aa1dbc719076d068641c8d0722a5065e0d081971875116622c8a028843034c7ae4367901e1e0c40680450ef61d4c1b38ca308423c7c560861488430c4c2108a3114363d2452244218842152c7778a0c8a972b0477643678ef620343c1804502061d4c2a58d2306ce39a430ac615154939a676c8e689e3f3c7c5114ed98f6210d40938a0c9cd32a1c7d38a7a86cf1dec3c18045101a152c69181030ea60c4c59f8d0d1442292c92f83669a4725a44d489e1153a2a7c22c8a3114062914812910299d72eb453044f582d613d249acd230bc62eb408989f88d87194c6394045901a203c49a907b0f0a464c0298f7f02061e1c6f3877b008a2c44675842718b60f8c15087db02d600548b786c70d8639a49288b231d13198c8e24e698bea13fa675ce69167e292c5108a090226091467583709cd31d1454f4b718dea315a022c0fd0ca617ac022916e92f72a745528d61150924d6081877b20f6203c61b91d9034a1d165ad8a80834b1ec47c84171871a29120aac171012904a615680f106b1040e3c1877b001a218c068c787228e034400d8c73005d03466f3810301a200bc07e8c9882071e1c3c287db193200ba068c787228e379c30e865f101e00bc8c48c9901a200343bd81030bd6326c8bc80f382aa28da068c7871bce05cc0d280d1005e40bc8c48c9918e603cc7448c3a81a324d432f81a51bce05cc0068787228e19d4338801505421884293874115c62e0c227909b07d62dc43a28aa3146e292c734809501a204240948bfb12f629ea734d10d17d3080c5764745926a379c0b98787228e188432f874492f717b473447458e8a2fa41f441a59bce05cc3c3897b0e8a188c3c38de702e61e147bf8ae319a2069400a497ba44e44d20d2c00d1db21e146f38f7f201625ec0d2835906e602827a5c5a516bd3cd631884031b7e223447c88b11e4a07722dcc805104616e435b4f2f871e06748119007023220144038ed1103632fc4484b8b801a2a7c4f089a912d240645c54f2b8f4e3f52794c0fb21f939867158b0b1b3a1d2222cd20508b22a041b0880d153e45445ad4459971627844d48969001a00bc54f8e6108b12f2e4068a9e9717217454e43afa05e173c2e99087096e1f6a1c1c86110ba00bc006838307020ed41d7926f24ea0c8464c907d01a612447748b8a843f087c1444383870600bc64c907d0c7a462c84380cd1796474c860922d096202525e5c02f20fa21740068491221249bc5608b8ba21242e45478bcb15390e0e42e879b005e41f40828c990c7a) (ReplayFast.packedGroup 6 0x18942a18e0f06462cbc58d834707ee42146e180d3052612446a885d3117e17b456a8005006e26041cc821895ab150c70783f906462b545bf880a95ab1a9c3b28ad49da700341768ed307f2209c78485431c1e0c8c1cb8bbd165e0fdc15d85ad1b853b4e2d68a8295ab35443998ad496ff18142d981eb22ed2b5669d83d883eb0fe41918397177a3b4c0fa42ed90ae0bb238cc2bb20de361a176c71905da2a44784876715a91c6640782ed101a0d9c52587191e121d4c5bf86ca9cdf021c0b14459975610bc5c781891582150c191880b0c0a18d2176c861175610bc5c781891582150c92d83231bb2383c1fc8fb1004e02e44448885176e2304469889d11520bb422c8ac31cde31841ca80e91fda16ec0b1808703f2202a737c1eb07ea086222cca751cde1162176cac11756150c2178b8f03120c8c6ec8e0f07f2496c7d88027110a227444488c1176e02e42db80e9072a2c6c0f583f50432361c3b389a905d93ec61a3834b07260e5401481eb08b222245618fb09c1f383c4f28ffd10ae27b27fec0a9014e0fe421784709c1f02a405383f9072e11d2700c7670fe1361e3568e00934f12ec2f485d487330e641fc8323068e034c7078e8f134e2f146d88999134200f46c38995097617a42064d878e1e13aa23ec47d1b0d171e79985c69fef18f40174ff5875204027f7c6f914413fae1b38a2107362a8a7f0c38d14953f5e1d18a0893cf17344f34fcf81fa2d1a7e5c69d1a59273e3d689ce9f63230410c4fa990120c9476e85c09f4b21dc44288af10da11ec7994fa38c7a49e27d0c01f1f193e7e3b18fce9f2b0b340d1807e9eaf280c5f38a449e57166c25c85029a9f45ac3c189970d92353c3a74571a2d61e0c62786c91b0a12e4257809f0ae23e325bfc2031ead2d462e985cf01f22b2c79f4aef81f62d421b3c36715ab218454f49898d9e12d404a436786ce203c4c448b5916a07724c4ca6d09a6292c510870d13da25d44da9007100e0e241228c3515de10cc2188ad5112124fe35482fb14da3cac73047178d5229b41508f2b0d250d9e1b3886107cb21744c48a3715222a9454f876716c2080c41283eb10310d9e38b885d10c22a9417d83670d922dfc248802f14f62a1c1f2893e9f1b1d2c3a7857b0a51344668887dc9e7b0f84226844b00292afe57180148cff027c04d867e86fb2c9c51e42fb957e0bec53d85eb06fa25fc79e885d154a2a6454f8a910eaa48744118caf0d1618941f5807f20da174c86084b101290df642e837c9e7b217454c8a9f154a3cf489f8a369e7b203c83d911c957704440868aba957f203c88e42fb9e7a2a6454f8757103e16dc55f82fa9e7b21745524eff91de129a740c0ed1d3d39162d38d409c6b2a043d58a7e926324c435d415d822205726afca890f522a2a5e5cbcb101a42525e5c7d11795356654e87a9152d2afe3148abe95ef126c35d457995ee2b8c30e86210af2005257bc17915ed130e04f84c299d3102471a8ea6984f10dc6af4bcf86c6223479e8e8097172e2c9024b5186b608c45a88358965303a4003914a88ff132c23f8e91025e13aa3a3c6610cca224232dd00b0e8e147c3bf86450c42125c0bd45cd98fa106463e823106ba31f4118865b168e17343674ac58ed62b3a4c4caa515222b0c54f49538c021cda40acaa5152205b47d448018c5e22123aec7b522c11a1e51f8629147913c65398a5f0de61a1a1aac9fd01c629ba12cc81f04b23f5c4cf42bf8b5a199408885e284b3207c0e48fe117b5072640a89531f4242e4674881f03921b9c427871f03ee2f3c72283631ed63e920e4c9531f4233a42d090b90ea6207c0e48e451f3e40d412c81f71f4a10e472b883b08e61e9c1aa4259839240d440f8f9f12a63e8467485a121721d4c20387e9104e3e8c312862f031e17a45e784750602200c3d388390db6197c264861921be13e20e4c259074626240e442598e5a42e45948fb1057e1bac54489d9218e1d941bc8ad3188610e412c8bb70eba3a6c4658563158a2daa12cc9531f4233a415f86eb15122b4c2d0865f103e101c3f488271f46189431785e90d2a2f3c5a1825912290afe12f872d21723ec467487e11dfe07dc2788439057e1d740e4806500b2101c0ed8d5889e31cb45948fb119d21f8471f808f1f6e2b7c3ae88d71cae3f2a15fc80104be13c47ca89531f4233a43d082be89e342e40fb8eff0e5a2ca47d88ce90fc2100c5d591731d8e10e43ae888d00ca13c2400c81f075a0ecc61382bf1f2a2f34400498992a63e84674881f07020e341cb8c271f2a1e8602887a10b4217dc66f8503091203b408f815084b3254c7d08ce90b422a240288503095a12dc4c48feb075a096407c80ef00fe094418b8f8c9fd73e544ec89a11652207c80c8c2684b333a44a98fa119be01442d0883519b2078c1bc807f057e309412c857f0fbd262607d83b31a96417a4a9cfe1103e2f6c4a984e11fae267c65490b916523ec42698e511016369c4c48e1d1fbe436c4408c7f187232e455c80c111ba21a42888495090d3f8642c8ce89fbf1b8417386da95d710e493f495389c2207c7eb899f195242e45948ce90fc2134c2d685af0b622f3c00689891dfe2e643708bdb05ce2bac7aa8c7f0ee6353447988910e5e101c43f882700960e8c4a94ecf87523b3a082c10520f93f5e4308ce89fa303bc0a84fcf8eca))) (q (ReplayFast.packedGroup 6 0x18f40a7922282bf218417d414f844608b463940c7a0fa18f42f583670d520e0c71590c5248237c438b8db8817b1c841dc8fc700a203bc10f807e810f386c2e940378f3a1e44907400585da00dc0438aa3000a0fe41918feb068e02f451082051aba349c4da802902be383c78488270a86064c43b8ed5121e2b5406386350d4a4722002c03705da021c551833504be053c9068004829f00dc04382ed15460fe419a8827241a0fda043c08703120fe441383351a5207d40a7408783120fe4413825f010e0e5c1fb40879e120fe44138543017a00a470783230e32202c21783f9104e02f492d8b8f03d61814043418985da3c241fc88270a8602f415d802902be383c19189ad085e496c5c781eb0312222443b8bb7123e243c0db880b1aae11620dbc2bb0d5a1ccc3ba40c7817a00a478483f9104e150c15d8e0f176e0c8c56a880b1aae370a043c0bd1e120aec1fc88270a86383c014888911a6221445f8877115e0c8c10c8be11a3e031c0b18087036e180a0a7c3f7000b0c8c70780bd00520fe44138f090a861c6440582bb1112234c1a385bb1b86053c30280051332260468f41f5817a3c2415d83f9104e150c014815f1c1e0c8c693842f07362e3c1a383f71daa0e642dd81f8829f02f478482bb07f2209c2a180291c1e07d4400414b8296053c2fb805683f318146e140bd86460fe41a5802718c2057c7078f09104e150c0c981f90d5202f415888771daa22bc44f8441073a202c39983d307b206dc05c83f502c5110601b82ed1546383c0af83f9104e3c242a183230696009c0fc86a903260ac477a8ed487333c24191880b085e1ccc92d42b1977a0c8c6ec803705da10bc55140bd86460fe41a5882703263c242a18c611c1e16ec05e8399056237641ec81b70c0a058c45489090c690e6605e85bb0326150c0138877113e39e20fcc32307f20d2c4138193004e31840fc85bb017a39e41fc88271e12150c01b8e0f0646226444f88a910ee3a841588dd915220f64221860502c507e619183f90696209c0c98f090a86009c63082ed1c1e202c0fc839d01aa26b45468ef720e907e6191880b1e12096439583f90696209c0c98543004e057c01b8e0f073226845488ed5056237641ec80b90d461a844388873115e227c46981f907eb3d8c074439987f2209c0c98f090a86009c70783231d423a7443b8889115e227c4698b291a3e18a4303415f806e0bb470783f906463c244138caf1e62150c2b685b7088218bc0af8c610696009c56f88771112227c4698b29073a26b45518b5d1bae2d6a0afc44107f20bb401b87e1195e3cc44138f090a86383c31780291112234c1cc815f0c0a230443b889f0ada16dc3b38323066a0f0c4058d8704be0fd48a789b51fd62a443858db1068e121423e80d31652269c6258a6c888315b42db83f9104e3c242a18f311c1e1f5c2208029109e0e6c8a0484f8fae1104784876707f2209c7988caf119d1f5e1768f090ea61d9c1fc88270ada16dc2a18f311c1e0c8c4b68a83151a213c36582031caa0d2a2b6ce0f05da23f44b680370fc229dc7af88cb11520ec4551856d07f2209c784832307ea1f5c1a585bb01ba181c40581f907a923f62b680370fc23c243b38f3107f232bc413844111fa29ec1fa88cf8fae06248bb839903d63d1446747d780523c243b383f9104e150c7988caf1c1e0c8c43b88890e3222bc46088d3101608641cc80c70fad23f622080291e121d9c1fc88270a863cc46578e0f06460ec47af88891152232c46083990c0e0d1c1cd8219000e1f5e0f591388c0f0ec41fc88271e120c8c2dd80dd1016058c0db860688830fe401b88271e12150c7988caf1c1e0c8c630834b073a009c0c9887711122214457889f11a62ca42dd80dd1016181c0fc89b51e5907e6220844303f23b92303d25b171e39bc0fc456d87f20bb401b87e1104e3c242a18f31195e383c19185ff1ec618bc47e8a7b12b2266443b8889110a227c46983f503ea31841a5839d165107d61fc88270c5e3c242a18e0f06462dfc6c240379c1e0fe4191800d10b23c2441385430ada0e5c5978b1b068e0fdc15d8877111222bc46088d3006e07d465783990172181c0b18f630c0a26644058d870d4236c2303c087085a180e73b925a83eb2a047b18a74806f0c8c42c856d072e2cbc1fc882707ee383c784854316360aec0358921110a16dc6e1803713522b540fa8774806f0fe4413856d072e0fdc7078323165e3c242a18b1b057622244698caf006e0e661fc832307aa45dc1708e76806f3c242b6839716360aec1fc882707ee0c8c59785431c1e21dc44f888911a60d1c2db8caf16521d9c6e188c100d623d4302880b1b0e07bc3508d3b095200dc1cc456d9da60fe442c881f05da209c784854312da0034541862f1c1e2a6c7988adf0fae10b44d6842b1572155c47e8767151a0cd41e191551112234c89f875306462c6c57c8e770976263c1ec8a690f4e181c30185890ad93b4e17683f910b2209c0068a830c5e3c242a18e0f12da2a6c798888911a621dc44f913f1ec60c8c1c9839516520d2c7698d858e32202a3ebc859103e0bb40068f0915361d9c5468335078645543a9925b171e0a2c0ab874b0e9e1f543eb8d85002a2be41ca912f209e28126a8ca750ece29c256ace0f07f23c24413862f15aa0a4a4c0cf090b6e1d941fc8be1104e) (q (ReplayFast.packedGroup 6 0x6242a8807f05a2040c8588fdb05fa26ba0c4cff7218a00bc7d180150542218464c885d101a125c61091011ede1d2c28f8acd1f2a344406640d190c23fdc862802f20fa32644068045101e034464d84bd0312488c7a489971f2a1d2c3ee8f6f242606921dbcac317150ebe01785ef075e01f42e785d3210e12b48c580cd1efe0a5c11283b687730964411439984b23c2a1b3c80f06ce21745244367901e0d9c4308a4486cf0d9c40f880f101a01143f08e310bd60e64511897f168208c46b08a3f1fee326483e8c9b244636ac14682d1058a02548c583b7901a203c230910f07c10e661b3880f101a011440f87e11c6217ac3d88335073228fc7fb8c9920fa326c6d584bd107620e432f861d019a1f6c0cc8c37052e33749268c5a873320346b0804486cf2034022880f005e28fc3318367181629121b3c80f101a01140178a3f147a2c441cc836714810e66407802f147a28fc314880f101a011451f866315a6290c71c871086cf016401c8da70cc63644569883f06c62e4447f8e030d2e198c31486d309aa260c287860a86cb1bec5cc434b925a354c50b41a78bee069a1a1d0150bba405a18dc0590072134c7974271936e29620fcc731151507d6076835881572ee453c40a78f1e334a01ecae70546108a01dcce3168100e605380ab135a00e401e803b132a07d47b28998807700ec01c803d0dee1b844028c3883eb02ac4d6803b007a390c63a89a0815700344da803b007a00bc2f5863d10c226a43d886e30dd21bcc4d08db31329029e4ce85ad1ca1029619591ee810b27fc4358a4081070a8c14d817502d6147403f40818136027479e846080bb3f24411405b8c6234ca02cc05b00b201740408083010a029c4f281f913d209c44ea898d005e02944e68e43063607d2052c27113aa029c4f2802f20fa124405280ab09a613a218dc0a710c22792138c0a713ca383405389e510ae35fc4f641f9814e21744f241f5a4d63a644f041b78b9a175c25e800f06b9029e05382711c7d04fe38d9008815305bc03f40a7836e27b44c680a7137202a442989e9027e273437b8d5a827f16b40fc89c5027e26f404280830102017402c805b063649ac34b81f5101627841b2871f10ea337a18dc13f137a061c38d89d10d9218a457f40a98b5a07e44e2813f137a25e404280830102017449c805900b61d4c054880706420cac1b2832d1382179461c84d5139a21cc11988c1063649aa054c753015202ac69789d906863e6c4f04343810a020c040805d00b2016c3bd8d4124d9029e0fc89c504e202940538bc8863707e44e2813f00b60c6a17dc987101506de0fc81b6856317b482f80f9168107e613881f913820ac44f4885313da217c4f086f11b89088e162803e83f304fc4de83a7044626e409f89bd074e09c405280a70282034c1ac827103f10bb61d391da83eb1bf40fa427184e20e344e2427184e20e8c4dc42718702088c1cb89c0844704fc4de8205044609c44ec90270dce356a111c13f137a081411180d313a2169404280830102017402c805b0bee014417685c509222ee431282fb24d60d0c38f89e103ea398c3d889e910a627b21a1c05b00ba0204041808500b204fc4de85f700a20bec93580a901561e8428189e10b361fc40fa8753078a27a217dc71b1e5608bc82a86d085db04fc4de86e70f421bc44f0422393a204fc4de80850106020402e805900b615849358271044643f2138c9d1139a1c0c2d54223845608842fb80511b16054403f8109023e166c25584fb09923d92102c0fb164208ac82f413f844627941d082ed10be27a417d822313ca1be48b983f313920ac44e0813f014e02a42398837084e1eec4ee80a504e21b647018cb913a2196c4ea413f8152029411189e50df20bb442f89e904e209144e28d8d040604fc4dc917305620fac1e789c0827f016c02e822313ca1be417d82ed10be27a48a6883901520294138823f1b1a1f844bc80a71272081409f80b70bbe2b6436d88811176246434b877504360d0c41242ed85da0bee11189e5074227b411189e50df202a40528271048a20444e242ed9c2a2782111c22313c21bd442b8dc513d90ac620191728447088c1c48e0c844738fc40789c5086a21544f6421f895a173a102c0a5014e0e940a041f987d645ca0fac0a9015638020dbc4351389057e8b5815f0cf21e0c3648c4f0ae2151c8ac8c7d0789057e8e083fa829f2a9489987ca8207040c6298b0081e703cc317862d111103ce4138823080e1dc444440c780fe40545b4404590ba2a940638403008a29ec0178f63150d0116022836710c20edc1f240c786ce01142fa8a37076a203c52580c712fe03cc3fe822b14ba2c845f38a0881e7405403f84b720d9031e1b38a3710c241ec5488a9f10ba2a943b38a7b005e3e9c543404586ce03cc43082fb018e28dc02291ec818f031c42e8aa5005e328a079ca9114da1bb4063886110ba205454f40c786ce031c4308a9f01e6217455288171d5a0624548815f0ece053c51b41898d921b2c25e8223045a1b0c03f415f95221a5c43080c71d5a203c52585eb06ce2174405893f0652173c52e868b202903ce0638a9f1d5a057c51b8e2301e61a5c35485eb06ce202c1948a5d10ba1a2c2a980430f49057e0798753029f217419e8aa481e72a4443080f305f5031e0638a91029e03440af414f86ce) (ReplayFast.packedGroup 6 0x189422b4ad78bd240546d94ad581ee2c4a55ec3a318fe3d2c5fa83b70d4a208441f883b0ad611b255dd03f1bca3a348b54ab98dd63edc4638b16955708b46da499586c6199c1db45eb8cc61a5c2f5903703ee2f5430584d513292a9e1858ec093db02dc1b649e99c9e28ba22fc45f094d27963e289e08c4f128c3138bf493c30d8c41f83e493bb094430949d593aa07724ecc3b5120d27561d788b693a3163403589068917122c36449cd919a0f924e4c19b019d271606e80e511d527063df8552937b317c3f18bb0937337bc73549b78cb231f432382991f4116461cd8f4089ff096c46c440d914a0f3a163c403069a3a9c06986bb09221032143c051075a164403f84ff095a0a1c128811f1fa10a1e14282c7050d164625b85910a0526d61228370910f1fa45d58887158126be2b58472935b31fc3f485a516be2eac4328ac1086e221a0a1c14314de16842fb83ad00a21c7c0a8850301a61244430cb110b89050e5378b11021216842fb886114fa2fec2f287130cbe132427c85010922050c6044861962204244308a8314de25744ab885910be2a1c542802d18fe1fa444247a18e3e1e824d4c7b707c9071614d81c48a131ebc28449a7879e2cd412647d590121d1222fc06b11e9030e22f87d5018526564ca850e88bf426422f49a184b6247c3bc48e9876623a24cec0950ba5266e40783e4933320b49088aca932b23741f2498f81f639324a7c4bd129d115638a8e2481871154061498d8b3e15521bbc0fd06ee01fa4c0cc4f0d9d25e61db8e668a6b0be436742d98e2636d208ac11507e9000e3788003055f1ec4037883880072fc437882d9167e06fc1da88ff07ca1ec467081d1104a208c0ca82af0a6a180409580030a190b663d887ed05b2216a4bbc7b11ec21fb204ccbcb0131029e11783a7014e3e024a7c78f0da124fe7bf8ae2927314fc494492d857224a60ca844092132a8c8468a908133026454a48fd8f6a47da479c271101520363b28763020915e601687e902090e3e403838f033a15e465f83ce8e8b335c2f2436787ee0f3a017c367101a011421a802f101a011447987b110c21d12479c83b008923ae1fa810481e7445c53e40a5876e0412021d015008601fa01cc0390149016602c80f28e33016438c48e580b23b52471c05900723ea2467c03900b23e92277c03900b213ba334c03900b219a23a3c03900b21d1a241c03900b2120a454c059213d0cfe01c8059067d226601c80591575224602c8f9e911b00e402c8bce9113016401c8ede8ebb00e402c875c910f016401c8f3482d300e402c81688a13016401c85088877016401c843a8ad7016401c856a910b016401c88f290ef00e402c8e6490eb00e402c88e285670164159426580720992049c0590125005e02c801690e7016401c8dae90e300e402c899a90db016401c8d3090d700e402c88ea833b00e402c819c90d3016401c8dca8acb016401c856490cb016401c8ec690bb016401c8f1690af016401c8afc90ab00e402c8edc909f016479245f380b200e42f9464b807201643254185807201640c2481980b247d240bc0591555205602c8c88901f00e4633480180720164553424180b200e412047d780b200e47b847cb8072016465347a58072391a149c0590525097602c803904b90f4602c83d08f470164614474180b2348a399c0391a6d1cc602c8d548e5f01648ff472180b200e480c4717807201646184711807233da065c0590072032a374c059174d1b4e02c8039129d1b0e01c80591b7d1a9601c805915ad1a2e02c80390e5d19e601c80591a75196e02c80390f45184602c8df88c0f016480f460580b200e47f2460380b223922fac03900b218422d9c0390b6517be01c8ee68bd7016401c8ee28bbb00e47a345318072016429845ab807225da2bcc039186915c602c80391d5d15b602c8bae8aa7016476444e980b23a6a255c0391b29125e01c8d56890b00e46cb445980b200e45b1444180b2370a1fdc03900b236621fcc03910d10fde01c886c87eb00e456c43e58072016455c43cf8072016444843b780b200e444643b5807201645c843af80720164443408d80720164046438380b221da12dc059111101ae02c806a83130164442412b80b22b7a082c059176d040e02c8d4c81a300e443240bd80b22af2017c02f101a203c7fb8c9920fa17ac05e9087231605e4068803f05a20b3c16283e1020636ac06690910401040e83e80450706096c92a91630cbe24a2068c02f20fa3fdc05e90870bd63264082810310c20342081c1991b562d0466e80cc81a302f45e58ff710ba2034022880f070604ac84983b724de3a647ea83af14cd02f642e880d008a21840688103076a49bc05e8189188e069205ec0d110c23fdc862802f0bd641f442e880d0aa21e9416880bd0fba1d0417e90b1248102f6430885d01a200bc83e85510f4a0b2c168880d02060ed464c85eb1fee01144078e61161602f46f58b430af2197c8bc43b5805e17ac83e897f076a0f3c2a88c331ee50f3e1da802f0bd625fc4308ff7218a326442e880d092e308404a851f044243047c08d110845040e4308ff7218a00bc2f5907d19322034081897f079e125c61080950a3e01fc1128d111af50f3e2a8807f05a20b3c40c410381a221847fb90c5005e41f464c885d101a01149378de1034a3e8c00a82a12136)))) (q (q (ReplayFast.packedGroup 6 0x20fc70c8c211456100c67586f709a62e2440285b10dc2040c3c989a698433014543865f156628fc63f884b14c200bc5418e1912ba33ac64086f709a62e2440285b102121b8411d810306fe0e9c50a4c099cf6210a602c85910852ff6542802f1506257453f875710822e6c67085591d552f264298a8490af38642698e410bce1ecc42b48439792210c5434bcf90a62a1a5e5c85114552f2632f8c0b15012ede5a880ee96932acc51f46858d0a200a4e4cf3d13920fa2425c84b21aa2a1a04bc02f15060e041ad83a1072e0e8c5428a15145627f42098357040608bc1158c7b1a7a025a590ca2b01722942423c847233a2a1a588c5b110152af67ba8f8c81970c8422240a994fe00bc5418a7d0d321d545df8347159e1244065908514dd020e150829b0106005428c90050151273e02484d30c961f1c70b883a91a300bc37c8a82915b1dc409545878c9e01f4021917b0b9d0d6e2c3835b10a229ba44fcb49133921460178a8307420e8c22dca15040a27f21adc5b70b0e0e040178a83115a214453e822f06b6034c1c68a3f05da2c4453090270e2a171454084911736116c53f4851805e2a0c428802f1506227c0968587115a097c2db8381005e2a0c4ae8b1117222a043d08a6109421c0c5fa8eb90c6200b40958f78915b00bc54183a11429227e1c68a3e90a30e8c4fe45bb8d2e07dc4424587805e2a0c1cb8a2a841721645434025805e2a0c1c6895d0dfa1d9c0128697001609241959031162e32545bb820b06d610cc3ae88ef10a23d0c2dd8de90b0e16dc27184a490a3101c231812b0a721fc22c3c767005e2a0c37e8c57142a1fc458b81ed13961a5c2c38a2b04063a645438811147e0e341b7836b08c616ec5908ce48b0f1d9c1068ace850710cc1f24025805e2a0c37e8c23004a1a5c6f4402592ba00bc54186fd0ece2b045158825080a0fac611819506c2009458b40d993960cac1b540259032080c12f8c15004903566f4892881a30c3450a8305005e2a0c378820312ba03442d880b701b2035461c89fd14c217c414184298d2e0b5e09f8a7c85070c3450a8051060200bc54186f112ba1b7436d823b09ae0a0c13f871b075a29f451f82c90ae21c5c0498fc10fd503468a680d10dba1b6c0f4855307f23d4c60b416386c229bc06e87b101a21b740fb8162835b034c06f80e513fa0b8c537416383d2269a05cc3c301723a8c543842913cd02e61f6802f15060e5c2378323068e062c4288d4508da223c5de895d07a630140f581ad01720b5c4688163115a22bc45f8383075e08642c389ce90a30f0c5408a51000a2a1444f885115792d0e46a830e957b00bc541839714a20c8c1f68347150e3a8c336846d08de30140c585dd0172371a44fca51000a2a146838851150d1ab60178a831502209415d895d0706227c08285a517922edc35685c5101602ec5a18859157a2a1a5e4c2bb04b62304472821b03da1a9c7b34bb792ba209415d86b504b62394460821b175f07b47104ba78d460fda415c63117ea150441546af89361abc01c880a97231d9c5c885a500b62574011810510222a1c7088c7f1e960eda302c38d0dfa096c30288c1130e2dfa5c8c6331e1e3d0a5c7c81b00de31e43f54611801a00bc541895d0c22279e4088a3e88bf00340178a8312ba0e3412e8a6f007608bc10289fd07a2279c0c38a60807700340178a8312ba20d422f831b033a29843d384bb0bd2346c01d4b8b94fa00345484b7f82320db45b1c1bf17f52d0e2e28eb901cd2cbe5af864d01492ca63a7874b213215ec7a84b1b8b9e174c25b8c3d00fd2c2e0db85cb0d9d1126046844895fb1bdc66249e78ea6379c41280fd1d9926d634b8b771fbe269a485c5d30b9e03e425e8c2e90c312f44f3445f942a003451040018012000422f47e38fc618b4314895902551f8e4ae8a6f0c6204aa2ddc21d10490b2621982c908dd08760178a83004a285453786330c6225743a988210ede1d9c10e812b14fa231434385bb145608bc36784910fc6207612e8a3e8fc7158406988608b771bc457683451d4e0c948b3824d0db90876537863312ba18c43b78189117e1d9c0178a83004a087438c8219064a3ba42dd880a8d0f1f943ae81b188da06c423a45ef922e1b740c481e91e8917862338307080a10dc4ea84748ab71a94082812b107615ac459854e86130914626402587421c2c1868025103a2c04184846d1fd211cc2f7882102561a1c5fb8c571166240c2af858d0fc6395c408890a86130e841868b010e16207401289b506123acc5fb812b104222cc23a81b103ba156c48185ab0aba0b9457e858c8ab70e84186870b160226d45fb882108ea06c440e8025061204ac45981dd020a3acc58885e10bc6156c09983b705ca2ff2580c407246526d638583a1103a0c3401289b5087210cc48588110d0d20763b6881c804b00940148272936b0ba43d983b7038204122f7c3a1061a1c2c2368fe9031a11cc4108bf718ae14ec2af85ef12b216d409588b30fc606bc4da45ef87421c2c186846d10422fdc62b855f0a76100c239818d1fd218a44ae85b502560624459889d0fc607641648809065a17bc0738cb08fc70c3438581dd0fc60b9c57e47e38fc6157c41283b7080a041257fc1dd08e90ad63b782b510492bf61d28d7295f31c4c25d85e90b422b5c281822d00a52b7e3a9882315b3) (q (ReplayFast.packedGroup 6 0x30a46008a2b081e29bc0178a8308523a641ad803b14c21c0c8c786971eaa25740ba83eb104e035421c83b711aa0f9446f8c29005a396c22081830c4a207c2129239139e27f20bac4291d322a040178a8306b600ec5308703231e1a5c7aa8e5b005a071452886a90392010c51f8a6f12ba116c41388250c4a03542208753084e10e40c18b0119260f8c1f083e5076e0c0414d808311be235403f8c290b3e097c2aa87270962200c0ba87ce88b73a640178a8306b61c0c8c786971eaa396c0168a6f12ba101c20188850312096c51584391cae227446c8ecf08e627f4187804901d510a6542802f150600ec530870310be2a0434b87b117310b461868d670426311477741c5807629840178a830e0629bc4ae80b9145621440e282d107e60fbc5428c7f085222ec082849f10be2a04049858b0d6e1afc7778c10885310bc5b283b71cbe217c54042d1885e1c0c5b28d07188611bc23681b30bba0b741db88dd11be22c446a81dd05a210a408288c71f6e0aac82386b888530b74034849f061e2efc8dc87e70fca3f9c31b85450996144a168c70316ca0c344e741c5808628fc05c8a2b14de2144217803b07e211bc0eb81db13fa17b41d4820500ae307a054c07b0bda03e42ec8b510981010e5c98a811cf600bc541803b14c21bdc0178a8314de00ec530838d150202a40218435011e25744328a2b10761e9c0e282d110461d4c20283eb16ca10a453e81c90ee204140c4845b06ba080c2238075076e00e465f445ba02a03f403f8d0f0b3e025428e8ab70aa910a63a98a8106c200bc4ae86a905b603f403f8b9d0a5e285462888e485b70d741ac822f24110b4620283eb14de00ec530895d125222a4297853f00fe03f41ae8e27005e2a0c38188d114fa08bc50a41c5805e2a0c21a838d12ba209c06ac1c51f6e2092021c02f150610d41c6895d14a2010c19483f31bb20712054c0d507e602a452840d581aa0aa40178a83086a0e344ae81c5811e428c22040a9805e2a0c1b08835007629840548a6e81ab00bc5418361106a00ec5308a6f0086209c054c3eb080628ac0548a7d0e0607240e284dc815301e43ce8231173a3052021cb4d14a100ee537802f150625740218a3f071a00ec540885f150a21645438b2310ca2f3441d8a2b14fe1e9c0548625202a2d3426e8a508153047442f8a850b4217a44ce869503ae11bc1f98a51032e343a01dca3f01522a1c06a803b14a202e45f3899308b628aa01dc7a914fe17a44298a85004a29f409f803a81ab00bc54185e912ba0354214819d142903560178a830de20e3464a84e112ba1b6c60386dd142a092c8a684d7102e202c190832d1456154c1fc820510fa27f40278bc717f102a65918b3e808729bc0178a8306c2035454086f105b629f434b804305a211f43288853150e3f0c0178a8314fa29fc3aa86f1150e0abc3d48a5113de20cc515926307d60e5c0548839211a25dc192866d134d11f62bc8a8485a329f454087db0bd22a0453e804305a24054429821f150e20cc7e18a5113de40fc20b82a31f0612dc5738b290af61764100901b0fba03fc11c89c918810b4603e80790f362a147098d6b078a1054590404394fa2a04021847d0f160b441628a851d3219fa23ec04314fa2a0423e87db950a1e6e74c868590222a1a23ed0150ea617a43c48acb08fa087e10f8b1a88fb11f42ec84911f7111f63ed81a301fa30ec5904043950217a43cd845d00860b441628853150e11f47518b3e88fb0f842138b3e85b700bc54180d5150229bc16d875308fa1e643c382d1058a2a1453f80030cff2a1c3088ea514a111f656b8a6e85b72b5c25d802f15060b6c50a83a10d9e17a4101823114560d3c7058a8501a62d5a16dc71b1555035653785e90b42035453e87130976140c16d88d1142a36cc028901515f21e446da42db8e2612ec6fd8a7f0b4217a427c84c91102082a06aca6f10be2a141ad802f15061f841b085e909c2257437586970af2035441288270ee61dc43128441011e063c580885905b62a1c0fb84391d4610bc1e7808d11e223644ef847d0426098451580af133a20dc8ee447d858e1aec25280090016222c23e40d5805e29bc42f8a8515061bac34b857906c213844ae83eb07e6101c202840314a228ac06a88230ea61dc4082806b11ea19fc35d84a50012002c44a847c8cff3b3c4fe802f1506217c542835b0dd61a5c2f4895d0406482c1ae8a1500a603f433f8d691022132454386e11fbe07dc130886b08723bca33fc4ad096e2af22bcc6a912ba29fc1dc8faf17c237a449641c994fa00b40178a8314fa257453f81c907722f8449c8cf485af25742d287e9165d04766108843180a2a1c33f884b108e197c5a48d0718fe2b4c5c48a51107e29fc16b825f023a15e453e87130ef61a122bcc02f1506197c6048c05150e2e2463f8b49107e0b5c37c8d0714a2211c4258ad314fe34841db8c2106b6257472d802d0af221ac53784070bd2209c312899d1456084c163499d843e267216bc3b51222023446c82d7145630844218a150e3e30241ad802f1506301454387e10cbe25741d387a113fa341c52880a714fa00b41878eb111090b5e50a8c21108630241ad802f1506301454387e112ba100c4d68a6f0bd20b5c614c8271cb600b431a830f16013086604835b005e2a0c6028a870cbe25745308ab318fe) (ReplayFast.packedGroup 6 0x2a1c5ee8a7f1bca1e0c32b8c7b157a0a6c7de85231e7904760178a83072e00ec01280431e26024454280b914a21b7c7a9838506423a5408b888f023a14bc78a814313a622c4459816310a62a1c78c8bdd04820edc53f8a15060a1ee455d86e70fdd050e0178a83008602e45288091150a0474297903f00760e5c0128321111e1b7c08b8f531e2611cc90c830d142a050c5438f1917ba0f9453f81631bca1e0c4dc8c7a82c71f840178a8312ba29f449787690875050e0488bc8823b00ec0178a8300860e5c0128321111e0e147a98f1301222a144ae812b1166077423987171e322f3a067c1bd100102460178a830076010c4ae881d1022010c012835b00763fa45438c7f1c220b5a012c0430076024454280cf14fa2e440128a3e819f010c0178a830de200bc01d804301e61f840488863019e10c44f340f383762d8a067c0cf01222a1402187e1005e218c30888350076058c2d285b712ba08743188b8f07ca0edc400844911622fe431987170fc6101457f40cf81222a1462c8091150a010c3f0802f10c600ec0b18bf509222eac51586cf040608bc50a830d04da09144f340918076010c21387e10b6e25744298a87164610dc21c8ea3041628ac04880f30c4a195c63d8831105a1a343448bf51772360c1548ebb199a0f8424880d3035a0d540678e3505821b448398ab51e961b9c50a8e2f07f502461058a2b10a62a1c21c8437086a207c01d802f1506010c0b185a512ba29f40488e290ed2035409586e911460f945da8d831b8103ce1058a2b10a62a1c7518439086e10d440f803b005e2a0c02181630b4a257407983eb105e105481f84170a5e047453e80911c5203543748142823b010c22d86a90a5e28ac0178a8300861f8408e87b1229a117c12f830d1c5e3acc23a858503ae1a5423e84e1198a1ca46a78a7e88fb00ec4ae8a610bee27f45e1902b0e65117e0218a15038a298425c871b0d91116e0178a830dce1c2447d8a6081e7214c5438439086e03ca048c20b1456214c5438439086e2c8c01d802f1506010c0b185a50fc2257453e892f1c522e3c04883e51e1e118c0958f150fe1082e4298a871d4610e421b803b084e104c10580f390661d4c01d802f1506010c2d286f10f622e3c3f583b70f4a3c5448081830b1a2d1c079420b8c4a31ec5dc80d3192d058e02187e106b62a144298a87012e3a8a0a1cbb91b06238c3eb40d59d72039435a886c812300bc541803b008638a42d285b712ba2e3c75483b7079e0834109816301a1010e540820b008629fc06a803b12ba3d2c63f915f10ed010e5408043147e024453e877b0e5603541ad802f007616dc541895d0fd2116c5ce8a2b08062eac560863111ca0aec22f86f714c2050c1aa834c88bf2b0415b840319d21cb40d881f7110d116e54080d5005e00ec3f4809114fa1dec1ad8a8312ba285437c872d0b4a26b43268f4b18fe2cbc2f08405060e17e44e786ad14c209cc389813717a21b22048c0d5005e2a0c01d895d0fd20244543802d05cf3d2c63f888485932fcc2e240d59cf62a02068cbb90066171429f849b020a21bc1fb4043950239ec540820b086a00bc541838d007616dc4ae87e910762acc5b28043080a111c32682d70ab60b9c7b4404388de209423688271f6e1f8c2ee403b94de03540218a870076024642c8a80807700bc541803b14c2116c515845f150a100c53780d50e1211f451f832105920244576804312ba215c7ac88010b121ecc3f7891701a1117e53780d500862f3a22dc45f14fa29bc06a845b1502010c5438853150a00944f3445f94de035422d8a8100862a1c4298a850c22294423e8a3f150a117c5fe447d94de0354021868488b729bc06a8043041505d67bf84bd0d9e0d4c2eb40d5805e2a0c1cb8bca808703543d88839107603543d8845b005e2a0c01d8a610e1238bc21b87e104be1ca4537817514fa010c51f895d1d662fdc2c585ab0ea623bc1b284d3229a201440383f909521b2c61c80b71896080c4fe834904c228aa22dc0d5167e10e40178a831c2200ec5308709008607163d88b5d09a62e6437186a3134d0356540817514fa00bc5418043147e071450a84551456217c542803b14c2257406a8c7f0cb610dc37b84299b4e109626981c9876e3ce434540d5950205d453e8043147e071450a8455145600bc541885f150a100c01d8a6112ba2eac41280d50a8610dc21c81c9109e110431a83b711f20aec4868b6f069a23c409b86f719850726201806503b633c465e89df064a235c45e8218838b2a040ba8a7d008628fc01d8a6114de0714515826113fa217c54281c9080e495c41342618bda0ea457741c9805e2a0c01d8a610e1e010c51f8a81038a28ac0ba8a6f12ba0724413882307d6101476789fd009209840c4806b11e2241c5f78cc284c31c3c29e85411ad907260178a83007629843878043147e29bc4ae81c9104a0fac20289291d9e22a429f8d6d13f90726410854301aa110431a843911f20c1c15d81c8838b00bc541803b14c2257442f8a8517562b0432d8543086e10e40e284410c6a083c47c83070393244468c88b903b90716201802f15061c3c4ae8b0103263ba41a68ddf100e0c9c13088710dc105d6214802f15060d6c01d8a610e0600b40e28a5112ba1a5c72d8f55231e3a640ba83eb104e0354220843903260f941db88df11aa))) (q (q (ReplayFast.packedGroup 6 0xa1a0aec66502b9030e17e80c289e313c453a492d872e38a248bce930e891fee3fd879492232e143a247358e6a1a320e7c1cf0d19031e2f480c6836f17340db438b874a2e7a01dc38b007522663758b1689f3009c4e240a78e26029a0d3c1a709f1119623288988f430ea43d04873805221ca42ac02b10a92066014881882b717dc0ad475180fa1d42399c02b0e650fee1d483fa8e3300a438c44c38136130a486c5f1166524262f68d7c91f71b9c648417182e21e523c3c7871bb51df63be872691e7400c3d748efa41a0112475d0510f5d238e572874491af345c02248d1955a1c9a45ccab10e4922a669487da8c37186c01246238c460092206c6f709a639046de87c50f8e1032451c25106fd225651a83970e89222e37886dc910f302c54e402f805e432216dc02f05b51a0601786808e0b00bc382486f805e2422436c02f11e509c6017827090c700bc8cb46ff805e1bfa056c02f0159215e017899e87af00bc1eb4851805e3a2a427c02f21b9212e01790ae908f00bc8914843805e441a40ec02f2225205e01791fc902700bc60a47e7805e453a3f1c02f20890efe01783be8fb700bc50e47d7805e25b23d7c02f15290ef601783bc8f3700bc5234795805e2a6a3a2c02f15411ca60178a688bfb00bc2fe4727805e29da392c02f14651c8e0178a048e1700bc40946d1805e1ca2356c02f0e451a360178a8c8d1300bc3924685805e2aa233fcc7514a5183e0158bf512b10316305860f0372031232bc491166d18de26a83718aa602f421883708c2716b46d6860c8c2313548a68fdf0f91181638f89668bc31c7c02885f71d7d17762698744838700bc82981c3148d167e85c873914322a2477c8a2e8b23096441240838e96020c3a441e58542112c0f245858ea62a945108a990f2a107c54f4583872e3fc22c0c02f10c500d601a8a66801b003401241fd83fa3ad22bdc9cd051d15d62c085750d2908e611c86128af3160c00a43ab9efe0eaa2adccc900fd142e0138029069906960d28a58808b011455145078a16141c475454593ca20e210fcc7d043d14ee5db85d28a473dbc3a7874b08c215ec79e4513872e3c1a277c7af23ed12a61098ef90b220d140c88092836f175c0db84bd0d8e0f12241cd2117061dec0ba874901060f8a23ec553064e2c42235c5410e61117e12681f100162c1a22dc0e302350ff605d89ec87f7003c6ba8ac6855710bc2ee846b115604ac1558dd286b70ea40078d7513490d562f88e0a85af1c2c13942c19dfe0f92105c8051df9059615d8d77020a268434b820d02c906b636b85e482cb125c4054143864e0fda08ec817101503263c189b704520f1425e8ddc81730e5c03284011aee03941a68809064a0c9c2e285c30942124c0c783f508ea22ec1868218812f1ec44038325064e384443886da81230e5c71484a109de3b0c2e285c101ba120c3744043840608ac5678c7b17c900ee0ec810f0275009605c8a2b01222a140648a7d10a62a1c04b852f001e009401d804317ba047453f40c9817228ac0488a85012e14bc0078069005e2a0c01d85a500861bf43b484a317ea1714312853b01a6315c3f58bdf0d6e1afc50a881b14fe201c34e8203042e35ac905835f11760ff451f838119ca15c204bc0b914560244542802f150600ec0a18a7d012e03241d083a3142a27f40d681650d3229fc3c4800f1a7905960178a8301222a1405c8a2b00861f840a1892f01920e8450a838d147e025c3a98a7d0d72080c417920a8193025c3a9802f150600ec02187e1028624bc53e8091017228ac012895d1e26059450a820b01921ae410188c70dd22f5c5dc40c9805e2a0c01d80430fc2050c49785a5012e1d4c5c780251e2629f40488a8512ba201c34e869b10a62a1c7088c7f075e0f3c1f28717115e22dc1fb880f019211ca0b2c02f150600ec02187e1028624bc2d280970ea62e3c0128f1314fa0244542895d061a2fdc62b84730582201c34e869b10a62a1c3dc8c7f075e0f3c1f288af116e0fdc40780c983ba035c086816501910b0635c8bb1118e2742105c02f150600ec02187e1028624bc2d280970ea62e3c0128f1314fa02e4515895d04be0e9c1d98a3f13fa2bcc3028807118e2b1204bc097041509061e7821d86620fda105c02f150600ec02187e1028624bc53e80b901222a14012895d1e26082c3128c7b17ea2ee4154849b02560624459889d043a28541868473137e035c09b853104e5087601d86251772034c0488a85017228ac63d84190caa06b4115920b22de28fc672886714a1082e01d8043004a3c4c0488a85017228ac4ae885313de2a1c5288f191cbe31fc4cd41ad8c4a31ec5dc841901a623a204bc0430fc2025c5288091150a214c7e18a868287024454280b9145600bc541803b0b4a050c1c683a1074628fc50a89fd0ac208bc06980f7168e058e5e886ce828702e45158091150a214c54380250076010c4ae8f1917ba3c4c53f8c7f0e2e11b41f5811d9bca189463d8bf5092235ba05cc091150a00940178a8300761694021895d072e3c4c08e814314fa02e432a879710a620cc54383eb1e3211bc23687170cda06bc2f14143823a00bc5418397007600940218f13012216944ae8e290dd23a74444411d805e2a0c01d80430a5e02e453e8769094640c205cc043017229440488a85207e047451f802510a6) (ReplayFast.packedGroup 6 0x2af632385d3156b175c71586830c312ac617981c2955b00bc7ea4aab82463622554cbdb15822a92551c0d3026e0b8c50440b1837e02c2550c1db0e2d151e54d8deb004a18742a390789537174c2eb86830a8e18621fec3fd01d10a0e2188282952b280c5df8a00951b1e7c543c07f18fa174c0d188328333191c6b58de503322a1671585d68f83149430c42818e7a1ce43e0850c84ff09fc140871f00a92a0e82580949503147c3a74a7f82e629f4687817a94fb149c3a44a77992a29dc35083f694ef325436e86db049621c217bc2f7002a19d430c45ff8a4a17fc53449a98f7226a2223cf4b088e0f92537c0510e3616542fb8cd90ae632ca534c64314c3149450ec6710c31264e0b980248deb1bd437887da8cf718f422b4609a29a119228dc3950e45122e0d6880a87d316b46a0431f86422ea217fd095153d09c6138848b0fca1d143d78795143a214c02282ff07ae18240d242ff8ea609c424589930fca1d143d78795143a214c02287d914c219044198609034a40fc4f6841504aa347439442558972166c2aa851b12ee0fa40bc817b002a19ec12a831f05fd298624587e50e8a1ebc3ca885300220112523c3930e4928762458a47008a026450e89930fca1d14530859514d236443204a69834a1d4c419903f097249746c8851694c3122c5238a59808a02646214a4789161f944298744943b122c40e48578c8218622b1c6251e361902134c08b0d3e159c2b1888116d61cfc16f81f107e610bc126839f04d211b2245c859008a122c32f89c889171ebc50e885710be2164022802f09161f6c52c8a470e4d296616c872909a61bec60d4a5186ca1ca2523c04506f2011421c84370e8a1f5c523880d1b4e0eda523c7e90e89122e02287531886069438a8c6f148e122c6c88618948f364451fc17b0c39287642f8859008a00bc50e8d910c7928763d78a1d10b201143a287630eca155c3eb89cf0e4d288e1d4922a943b28745114a2b9a5a1c4250eca1d10ae217c3a2862504e21ebc515863f0c862eac4138b4d0e4a0fac0d2823107ae45bc1ab8ff51d7528ae3eb8663104e101c406888d907e223242bc85f10ad287631e8a1d10b236440224a1d805e288a321c63f0c8601fa502c5010afe3afa4dfc6710d2909c6138800d10a226fc3d749ed8c8227ba138c7af04e21d144f68a050f2927b6138885f0e8909c64f6804504e21c9c3d787d7142a28743f4880c943b1f0c4464a15808a27ce428883a93db21643f2448d891a37f21b5c65f0c3909c650e8a1513e627b4394879b0ea60dac1388b9d0fb628ac1189015247228ce6c7872294572e74409840f082234521b5ca1d0ea627cc50a879b173a1f6c1c4824510b21e6c428836a943b285442f87450e4a2874511c859008928763cd87d70e4128563d787e50f2a1d14502c853008a21445ee49fd859a3e547a649ed93da27ce42b885f132527b616c87e5069e1d124f3c35906ba08bc1df457b862e3dda123c69f10b632540fb824708bd0b86170857a93cb12d436449cf8d4a0de24e6cc4303492186430835a939300bc41c49c58a0a18624dfc379008907f61f38ae303f926e604d81fd010126de2098f8b16b204041ac835d074e2b424d6c3e511ba1a645828b07001612044408b6b0dde269a4d5c045085e26961bc87ae934318648d98024933f358c63491fb0c39266e2f88b68932f16cc0c449938f5e1e543aa868c92cf008453a490d8c5220848ad47e58f5e1d5c3ca45e39c0629e208ac5ad117622fc1db87470bc6382408a47bd90a61f945168859146228d43b387250dd625ac4a4800d18462b3c314862d0c5e1adc4128985080a04140c487bd092a24342d983f51016030461c490d8fca1c945168859146228d43b3896b159e003445cc1ed1c091ef60c488f10b6a129400588188f231a7c2de9088862b1a7c3de8b3885b30b64486831485b32be456b879105b11f9642c8853146a1f943928a31117225244088a2312ce09745144967801a1c944a4914d033a21a45058a27027f17a409f47e590a628d44b38a310f6a1ecc4a4800d0cca0f9440886810fca208c412862d0c5e25b6202812a8fcb1f943b7876d0256101c580882692cf259c4b685f70bd227cc5148ed716f125b64b38e870f4e00344b68753029a3e9c56f8a2892db1d2c4b68a29001a25dc2488bf50c52214c51a49778d921b3c38d899692db12ec09f89aa92cf289c624800c92bb045c1fc438f8d4221a208cc119071d0e26557879b07121f6a49cc7ed0a7a1fba497c1e30c861a52003c6e11fbe269c00387a2812f1bcc04b42b380ca0aca062c80901891f5640387d48c43169c5c0415d83b20572041c9e30105000e3ab80028bff01e47de401b8bfe006a00ec5ff003906062ff81808a5317fc294452d8bfe14b2012c6210049186630c80248c3b187401248cfa3aa00920bdc17b004905560aa80248a43148401246458c8a0092324c6490049185e30b802482e705cc012417982f20092323c6470049146e28d80248ceb19d401246718ce20092321c6430049190632080248c7f18fc012463d8c7a0092292c5250049145e28b80248a4f149c012451f8a3e009233fc7e10d0917be01485ee870f009c46740898c520222159c0610565032e1c380ca83f307e43ca443b9e0a10ea17ec62919f502e633f81a480bf017c05c42878be2)) (q (ReplayFast.packedGroup 6 0x38ac0acd0790c390326039815901910a260d1819b0e02175a064c0c900e601541de86511066151c5a3879905e637ac0b9803f0bae30dc34184b50d821b1c30c852b013e06d41448fdd134a2f7491442f38c3a1c0483c40c980e603240acc291186e3f744d28bdd02b10a463288547207d03260398651019220ca115cdeb0c3908761708b0c819303245138a3b13f229b40898ffa81931bfc2a3879f058a1d4c62d80c902b328bc5008a431532044c8d88962819314541278cf50d3220ec5b28bdd092a1ae43e18da11592280c106846480e70bcc386881100e501d60f6881880e701cc20d8419018e217c386836100e6003c32c85350a5e104c1f580c904560cd42e6849f02a61cac37f8941113e191c267897d15222974536842d085616b41db808d079e3f2c45d88d3133e11d4185830d0e2e085c148815900ea08741ec499f876e076c082809309a6262c4da497d887210dc21783e511ba1c1c086885c913f2a7c2178a56893f01cc209849f10cf44b421792208b9b01cc007852f07d608ac4a085cd0f962104267883188da20c4237484196b62822418c1d91541133e8248a6d099e198465b47cb96b62a7a2e6c49f0b991e368f98a568e1b214c039870d093e104c61b8b5b1fb9127e00786590826147c4d0849e8a9315242e9470d80e61e3442f8073082630dc2e6d1b72259127e32c8a9a82a71bfc4a0852114da282452e815d02a501ce3288853093e01ca0cbc1971e7a16542b9869480e7214c03941b79516285c6af812680e701cc0db80fb0b991c163758a90836f01cc0db85cc8e0300946b1861c8b9b19442f485d2852f0a5c17a8081003506de03984e10ca217a44ce81b70a920d3c2e6885f0e1a1c142908a991522210c5048a9f14421d5415f85ad171e1c0462b83b70a72399a2e6c85f00e619442f480c9036e15244198c370ea61a144b991b714960bfc52e8b250f9515264d0899f0b9d06de03986510bd2267407e81b7018e0a5c17a80811e7a245400d8595137d06de064865113de06dc42f80730bd2267407e8549018d045608a82168a93007c03e829705ea0204230801b013e14ac2e786190922197c18890f489c7114c00e40738ca2214c039849f9bca20cc6b580fd00f61c2c1ae8359074e17344be407390a601ca120c4e31081054e2d68a9f15322a4487a87551b123f2c5c7849509de0902039c85f225a01cc24f81528a43198c5ad8d072346004452b449f90be0f763e88d9082a720cc0db885f1e021d4c0a983dd1b3a175c83c89a1012a18742a48d81013a14aa1eec3dd0c3200940e68cb487bb141485c87d1236e1cdc8d14153906606dc42f8f0107ba367483c86191606054c7c543dd906606dc42f8f01003e3adc09e8f3d07ba0b1430c8683007d04f62908a1c80e70324115883310be1d4c0db8f010dfe0bcc4188a4b152228244ba8a6d153e210c54c8113093e271c433820314ba3db40698073027a00ec0ed84e50fd61fc43d6871690631bfc3a98973062219ac336865f053e186430e8e2b160615242eb8831186e44a404e852b08ee26945ee8e11113e0f3a4d2cf5714ad20c6188866b0cda118462d809f05aa14ac1e7847710622f7444fca4300724032418ca03148a00e462e429f8cc60c420dbcfcf036d08d68188a908193032414f82350826003c418889e82ef03ec0bb489f9022011442f87951ac2147c4d08a9a846b032414f8651106635ac6f2878b0f1203f41ae8359074e08d42e6c01f202d0a7e32880c910be0a7c20981a510a6296229ac00f08261e5c25e85350bad0a7e2e6829e8e1b0884905429f90a6011404c89cd0d1a214c02280990f5e1e54780829f24c61f6a14fc853074e0a7c905822106b22a0c38e89b9003a2b122e6c853008a02643ca827117da0d3c3ed87290e1a2fda1e2c42716b5032617983c50ca203242f4899d0b9a1e3620c841b018d17366b580fd06ba0d6411083be81930f144298851008a194406485cd01fa35ac209800f16b6147c4d045cd90a601143288b5b156a394a1e2c3c510a601121e2c79b086a2692064c5cd10a601141e28de50f0606dc0648413001e0be4585889e878b1ebc1e287951f8a1e6a1e2c78d0b9a0f140db883300f601f41a98d1495630e8c4ff46ad874627e232bc3a30c8f27dc0188a08873f0e845104177896e05da115c2f3073e08ac1d18656845708ac03d807d07022ac41cf8125018e191c42f86ad0f2e2c2c5a046ad80aa1ab4430828504a634e232bc39f10be280c115807b00fa049406389f90e12191c209865104060be411785d70cae27fa323c85f0ca208ac03d839f15620e0476783571ad6080c4758125045e0e8c50189c713fd08ae1cf8ab10702003c767835906ae03f403f822b02490e7e558839f1e523b3c1668c7d24710e7e55883810e460e7c3ed829f0c8e003c03f80fd06b1191e1c08ab10e460e7c3ed829f18fa2b1c1ac8abd0826191a563c07b15621c8c1cf87db053e031c391839f0fb60e04394864710a601144418ac48c8f0694429864690c3015435682888c8f01142178045156221845ad864690c32184391839f0fb615841178bed01fa344c0074abd86b2175c25b800e8c8f011434683810c8e2af407e80fb0e460e7c3ed885f0f2a2b144d0850505de1ebc6b5851f001d2b1607e864708261ff44f68a8300fe152425890790c31) (ReplayFast.packedGroup 6 0x1f7441d82d5247a06fc0c0c1c5113d056607f912d10ce46da07fc03f0ca203fc09ec5ed0a2903fe043803f0ca201cc05480ff0f06379420a903f082e12f45a0813d0bad02a632882911bca20cc179809f82e62d1a01fc03f0bda194403982e30b9e03e42488e2b013e26840ac8acb1ad6107416180a882b3148487a409f8ca200fc2f685cf1c560b8c04f80ff13322d4420d40ff87ba44b204fc651007e17b42e780871c56161c012865f0ce201e481f882f096214d47fc912c80f320cc1118f3c807f00fc04f86ff00e6194407f807907d631dc0ac85d7202e11dc0c087a71b2228dc4ba88ef153e29b45488a09024629741a28513205608345e283f707ea024c25a8188830320bc55b415980e600fc03c8c77034624ec260815880f3027c01f80ff0dfe19446b5883300f6060c03c875312e6061406985d70ba6405c348801f0352060404d81ab054a1a4c3d38d91153e29b426787eb0fda162c38b4185813e00fc07f807302c205a651b88ef13d5058633181a082b300fc328807302c228dc477812302b229720b0c03f013e03fc5ad923f197105661f6908481ff194403980ff02b2107456582c30152175c83c822a82b3068c0cd85d71c56009207fc651013a38ac0cc8158813b26848308618807f01cc04f80870ca200fc07f8deb089e04f42e78e2b013a3ffc00a85750e91027604e9246827b1944348868f0d0604f207fc073010e0d841e1809f01fe194401f883307d640fc2978169082e175c79f816082d31bfc43c88ef153e2a4450484cf057e1a5c8b3844902d105867158f8302c23a7c0b5c1090e0d058671590a4827b20cc20b903f1bd6172c73e844f24ba146400a8131889a075201fc09f010e01cc07f86510ea61e2c5658ae90f1204f46f5816b0bae405c2488e2b091208d4098803f0e860a8434786830af104c6349813107c1054e59f87ca827b1d4c37f8ca5089e30ec1f181b5046e109c42087cb06e60e744308b3f14da058454840ff8ca20a441de8d6a813f01cc328809f049e061474280fe813f01cc04f813d02a61484477413d8ca201cc341841905e5027e0398651027a20cc3478291030a03fc01584910bae0e5c04f40ff9086198c6c88707197216b441f848f098e206c2658e9d08ca2a5204fc833207e14bc20b83eb00e637ac2e5893b01fe4974296809f0aae17ec2138168830b28dc5178011146104f622e80870ca201cc417813c82d31f2c4188840827b04f403e85510bae37ac07f8208827b01fc16283e71e7a02046f59017003a04f2043c85310be021a064c795008a21440b44087810e03242f680730d0219440c28a3714960c841a783fd093d061604380c90bda01cc3408651069e062c0c283d518d60ff632882e301a603e46ff8d6a87ab266c4cc9040830b0324043834f031604b403986810ca228c478f8f1905c6266c06980f91ad60fac81f846f1f1e31ac708818507a9062e06485ed0ca2062c1ecc5210a91062e04380c90bda1944171899b0b9e03e481f8a8d095a20cc16280ef08c20a5c04f8c6907b1021e42f808682d32f743d740a99c561d3a043c0c90bda01cc340865102d202a46f283eb0a2a31ac0c58087146d062e32880c90bda05a4054851500e619446f28c770f0634042f682e3150e03bc14c874b0f4e3e42054c169019204b403986810b6e14ec51b8a4b064202a461b8a5d0dbe0fb45e083470316274c44d83fc815317b432880a91ad60fac043453b82d203242f686510a7630dc67c865f16b6161e71686188a77194405486511ad640fc2f6853b0546161a29ac51f1536106e7c180ee82d303242f680730ca2106c29a8a3712ea2a7c54c8a4b06423d4c28a8c370a9229747028d050dbe133c1f686a7022e05a229ac515053e152228ac5cf121612f43609040883703242f686510836127e7428842883703242f68651053e173c71583d98c320e1632f83108193217c06442d1a07e2a3475e883281930b4406485e900e619441c283d91fb90e16039838505a203242f486510a2a0f662e9821f9bd60f640d1841501fe087a1eccd6b187601e410f438585a203242f4865100e6394c6f580250c3a149432f8675002a0e1467c8fdc870b0a4457142d1819217a4039824f069e0f62127c6510b9e394c6f587008193217c064885100e61c943cd83850e4505861688a208193106c06480730d0219444a0849f1bca0fac0b08a37141229b454f8a4b049e3a3c0898321099e0dbc74882830f260fe20b0c07302c1127e03986811282106c064849f02c228dc5488a09153e292c7ee824f125a0afc2678113086240fc1db8ae10a5e04120b0c6811282058428acc3716b505861f5903f15d214bc28a9151099e14bc1e1872b0b5a364433183690f4e0ba44d491dd11ba21740b087488a2b21043e58b651061127e039841b0192194440f8d6b0a2a2d6c24f8c368a2b1a044a08a0914da2a7c1e88a4a896b162c3f5449f830616dc24f8b5b22a2174c34881a902ae16b46c8866306d218344d48df311be18ea24fcdeb16b6109c1f1441b81920a7c89643d9853e28dc5488a9914961a641908e04819301cc32880c907b237943c182911fba33e47c8865f0f4e18743a5819b058610721ecc0730ca20f641488fdd19f2197c30e84198c3237ac54243d9819219446b583bd1fba33e432f861d033218621dec99302e6))))) (q (q (q (ReplayFast.packedGroup 6 0xe148c381090f0625d424884931bba1b24368827b04ea0dfc61b8a4b10d208da02fc13d007e29ec54f8a6d0e1200441c284d31cb2461c60181bd19161e0c4ba805f0922456491885c11d72139c2758749016e04bc31285890f4e379438b8b99229a0fac351847107ee22d202fc13d007e29ec54f8a6d0e1200441c284d31cb2461c60181bd0f0625d46ee86c904061b441178e6b146e23bc63d805f177a379452e83eb046e0a442364385827a00fc5488a7b153e29b4168c6971faa134c4de4291899e1c5a0c0c2e914f625d46458eb901e60edc0499030806b00d44f7413d80220b441488435086e10bc21c813d007e0be46818a4d0dce06041a0c25f0da10be66b0823685a30a4409e80110dfe10d421b842f0872109c3d882d10682294c4a882f914990d0601f834112aa298c51d85a51b22190434b8b2b229a0f3c1a78a2706db050c7b3434f882626dc6ba8d6a86831cac40f8ccd18f60d045ae808d123e1cd40e284d3100e2fdc72c87530ef227bc6a38a2c868321e417cc4a10b4a0be2187c44f00290be65ae8eb9076e0b8e04987a485a300fc52f8fd514e10b3e33a801485230a4441d42cb8f4a1c5c3b582a593a21fba14cc093052f163438b87f085231ec409e422b8cda152a0dac64110ae147c293903f00fe28fc0b98c3a827b004401f813d14ae06d43c18d0318861e9c3a491591bba080c5de8a31044708bc36841b5827a227c52b803f00221cac40f8c430f4e06d411183a107460e5c50d8a0314620fec3e587890a3e1d22111c03f002204f444f8222836b05c40da413d807e00441158427087210dc6668291027a364411b413d94ce29d454584a114ea207c8738df517ea364475c83af121e18e4297903f027a01fa148ca75106e300c533422b807e004411582910f9608da148c22307420e8c1cb8a1b140628c4209824f87f6195469e422b807e05c4522822310761e9c11542378f0617fc320821f05ee147c81f422b8f0635243a48c7b22b237944f78ddd07d62fa451842238e56207c0daca6714ea2a2c2508f1317ea1a5c54586ff14ce25a45ec87fb1bd2231c3984011802206d454c91a3236d06d60da912c843f1904419421d8cca06be0d78bfa841318ac67f41b5802206d44338bdc828f051c22341b5913e46dc54f414794ae25a40b88a45065240847d58d0512b9025e2c68eb2804300845388a290d322b3c10a820d03a9004600887950e521bcc00880450f2a1ca43d787ab19890046896831d007e051c00883dd0c8243c41cb84f1112e1f444b78f9d236e38445ae8427086a06a4419903f0a5e0824532805f012e06d40e2420996ba25bc70883cf07ca392c0958d7703df45340a141b59a8e49b20d4cb47105e04f2065cc7f12d228c45228ac90642032c7d581171a0a0d9a0a3c1472259068e01c83ce828f00443e88413236e109c1f18d91013f027c4f6403598f6158c1188b4a80230f0c01f881f0dfe068c0088413217213c489690db006a080c1ab8f6d01a6158c4f78f01028e02461d48148806b1bfc35c8bd9006900460d189e9072e06a4104809100222c7c2d381b5100e189c3318f4b13c2144c6bb812a836b06d4405803517b20d045f140918dfe27a41cb81ef100e1a648fc8a65152629cc02f80908413068c37f89e9035225845448a63151629c42478df718fe3d2c708805f1c9602920f7c1b5006a259c5ec84a100520aec42585a50a86035437441b58dfe1ae410a820d036a07545328bb114e507565f88bdd0f5601bc0df821c836b1fec53a41a982da43d20d1c68d0f5e1ca43ca8e970e4d0046539801114e905263a681011d6d051e20988330ea600fc37f83350346051c40288070d322a6453291b1152629cc5218be311e60db47868f13088e2bcc08b8d2a828f00fc37f81a3082620cc3a986b70d7205b4101829f06ae3db40a483851e02104c419803f0352051c34a854d0b4615bc42b41a99f0a1d3451f4149829217f20d1ca8915222a2c7e28a408333066c30e4143864a050a0c5c88f061d06162158e7082d3083435d41618802024a0acc4c91369051674e847c827b05cc1f140f985ca21ba054c51d0e91021e28f802500f329fc0bc87ce807f214c42f803e80e7220c513403f80e6021c01f80790ca217a42e784ad1ca6034c0b480a901f203bc063813d1ad62b2c14c82f91652080209ec03f0ca217a4729808700e601e406983d902d102a60b08e5300e637ac328861d0cbe068203cc6510bd2173c25684b71ca60d3c81f883301520f5407c80ef05a22a3403c8297059e0b2c2ca86710c321a542468147028a140478e86888153173c25b821f1bd60b4201fc073007e011405480ff834a3f0c3ca40a98f2a0114328809d027a3584054409d8f2a0114394868d09a61aca01fc03f010e194404e85ed1a020b8c48585cf01de03e436086c50fc62d0410082c31065027607f8073013a037c51b897511de2a7c5368a090246297438485ad057e0fb45de84cf10163a3c1a381ef08fe0fe41f283050856074a06fcd91034220dc0a9409d813a00fc0ac865101fe37941f58073146e25d44778a9f14da282409190850de2134c1a3849101be13ac2738aa3025e16242c5846f08ea179c0df8716813b021c01f81590ca203fc04e852500e6151c6f2878306c2068432f861d033630bc03f86e70da20b0c12f874b0f4e) (q (ReplayFast.packedGroup 6 0x10e1e18067008a00fc5488a9f0dfa29ec64589750042004427080dd01a221bc34b8b2b0566010c510830d04860a9404881a08087011437e82b30d2e322c5958a4b12ea13840218a3702fa0c142de8401054906862248f1305c5034601f802100ce2a7c54880450dfa29ec34b80f501a103761e180450dfa29ec645897509c2206c06e8a4b0d2e1ed40d08a37036a010c3138a21061a05141db84491e2602720d0c7b50d2e011437e8c8b103624b40beca7b191625d47b38e9d022a2fcc91840438826010c905414581e6087423940dd808a1bf434b87b501a325d47b391111ef60cac3ea8a370aa625ec0da406781a2019c0d28c4300ce051204bc8bd0b4a3c4c049880f00d2128c35b85c50d7e1a7424280dd042d019e0688021002206840ef872b0d0a3df4270803f112e0f3463f8d91107638445ae85a5086a0f9404683b70d2e0abc45e88c91202222c405817d0522019c04b41a1a1520344010803f1b9a225c3958c7f0342198c33587b10b4a295c7e587c70d2e0f9440588dd0662154c1fc849b090e0854818417d876e2404049829709463c5435f86b70d3a0a62068c0d1038e05f4177434f8ed60a92177c725007e1c9c346879500421a1439587d705c10a9649c82a485c70f941db812b0126128c7dc42e192de36447088b5d055f0f9446e83cf0d2e169474e880b08fa050c24d84870d6e085629b851082fb05f40e3c0d1028b1ec43ca40d180421cac40f80d1042a05140e382af12c228b41cb868502cb45344b785a51e9638441f283cf0286202c6bb86a30f4a0fe449e8d830a860592157c145042a034400884e1007e225c15742c58a3e1552157c96f0b4a1bf47a5883b1c2210d404683b71192240417180671d7216343f58eb30d56202c5ba829183e609320e3c21502fb008401f81b51076109c21a8ccd02fa31ec1a74145842a034401f89590efa29c40e38a2912de32ac0a286da82c30edc25489a7139605843c94145907238442ed8144842b1ec406841c7804206d401f813d105a198c5ad8ab3084e0d3c51e40d1807e25a453a8a8b21ce071c518839701a225bc34286970db61cb40a240d19516206c4b48e9d18fe1f1c34b847d076e0ebc1e7911110163d9445380d1064e116a0e3c021038e36440da41c7807e439c5458a7500421a140e341b5882619044f68d6b0f1605cc0da8ae319a219c400a41c79036104c4b4872b18fe1f1c34b83e5079e237410a875315961adc0e381830946286c4c5812a842b0f0c4f789ed0c4a198c3e586270c2621720e3c9690d721adc10186af24162912072c291008900860108011007e071c0728a991522322c55540e585221a1410a80e514e628bc52a91a3072e0fb441e866303ab116462140e581ca2a4c8738a3114ae1a6469a41c780420044270803f066a07540228975153229ec54f8a91191629743aa86fd0d32271c6c4832f10862f7c24d87111176240414c858d0f5a071a14cc7f118ae0c2c10b41d5804200443e889cd0fa23df40ea87d10532310c52a42998d0a1f447be80e589c21d540724291813227320eac1d5151109ee24d8366842b123c0ef41d5a1562f72072c7ab10722efc3f5855d0a72163448082ef0a4223dc47340d5864a269a036c49903a90086008803f00da008406a8a99153e1d5454840d580da207c01f8011004209c4877839712ce138410a80d504e22a24247875b0eb225bc7a58e1124d60f941db8f0f1aee039445e8901069a0c942c68eb3043103565aa85a50eaa1dac3b480d51e96384463f926c842b2d542d28a9315161d843af8e9d111203540a4c1050dd204e6331888c80430f0c27090b90d0a008402287270d1a1c943d785a50f2a026415787d712de38441e7880b19ea126c0a140218d0a42e40108975153229ec54f8a911916425451b88ef21ea42345678b8f03d2085413b813880431f4434290b9112e05243f68021151228b4277896f17ba1b6c36e839708fa118c3c941498fa242e45498a75151628c46d38f67113220e419282150cda074417083788273362408ac49b064e050c42a83cf012303cc78940218dfa024401085a50fda1fac4b783051e2a0a62010c02114e5024644b81fb1b420e5c37e892d0b4a1ee43db849918fe26a41e783b701a2039406e843a80db00fc04882710f5e01143ca80990d1a01b43ed81151b2227b208ac45d0d0a04e4209814881231a1485c8335007e02444f789ed0c4a31ec30782a907ba2a6453d8a9f1522322c84a8bf50eaa320c4e386db1b1207b426b827702290246209803f103e11740488a99153e2a442c289c7040605267b6835707660522048c011007e138404887d108ba1d4c342827b084e10e421b8f8b05160b1403f852f052216943f58299971e25e2148ca73161a29c213dc7d10d0a46343f587ed12de3c6478a830512f102463e8845d0ea6104c5458b27148a22641018f6d01220d5a04ec9010531017e0fd837c8023017c008804504f6027209ec413027909ee3ca87b11ac208dc4e6427596b608da09ec9ef18f604be14d8522816f202c48e8b18813b027402fc385007e04f453d8a9f14da1c244ba80111916300c8c384d3037a396402f82752462170475c84e709d602dc09786250b12379438b83eb04f621ec458804b03ba0e8423a427b91420edc218811a84eb017c213803f027a29ec5368a9f0022) (ReplayFast.packedGroup 6 0x1a7c08b40698d2e1bf404e8fb90d761dac0b2881900d23aca04ec49b10aa0fd418583ef036202720a2cf7b10a9003e429800e827b0fb40be412794f628f421a918c822f202c3ea8f7b1f56270207cc6990ec203e207fc3a906fd03e610886b881cb15b404689ad119a237446482df1a16117a06fc1131899034621c843705c5003e42f800e818702c422482e901f102a6060885c813f06f40e44099893621541fb86790c561d1c73f405f8b4e18ac8d7403f8dd6220201ac6eb14590086539869914e100460bc86750c39003e01a800f01fe0112007c0110042017c01a800f013200fc47783971b462dca01fc783070200fc092835b00f619542cd84b90ba215544a3851d023e0dfc06184f28133039404c88ef072e1f445b94099807e0e7c1d08e06807f1c6c7704035801e008400880350f06067c09e88a91a52291a01ac05f0042004401f8035008900fe007805f004200443ec803f072e28c44778c0b0cc602a201fc3810826051c1ac8357024a03dc0fe8229137207d400e809e801f003c0228795007e3f0c0d2403f801e1e54022802105f2003c022805f0042004401ac0990fb23644054400f80be008400884e1007e037c4ba8a7b153e00d452e80d10de2003c59281171442048e1868069030205140938eb312720a947db858d0856276208bc71b05da45ac51b8203177501a63da8b250de20c340c08145076e22c4480811700d20fbc14b84750576077413989b102661b647b24117820a05941e48b70801f1e0c52e8975103e190410f80c907d6003c0918a371aee0d14101916b1bba1c6c2488a2117ea357437483c91e2a2dc2068c0df006a297401f8a7b19162a7c4ba805f06c200442708a9905fe1a7c3788add1a822cac8a68e4b065e0cc40af83f9060a0c3460b4035807e037c53d8c8b153e25d402f80210d520044270881f0332045c3958783006a034451b86f1164a1e9c8a6819f14420c347dd8eb312721634481890511c2050c6a38778833f1e0c38d8c871575045e53d8c8b03322a7c4ba84e115320bfc3788d41229a2b745928e4b022e057a0ccca9f12ea138411b8a9905fe1a7c378914d15ba2cac725815f022e35020b2cf1513a1057e49c87ef054a1634789890101e60b941db411783e625d41b08305061a28841488147118a28dc19383f881bf057c06f815f0042045c3c1872b002200fc40f8641043e03241f5800f0332067c3d88b73188625443788164833f00fc7e18a4e833329d452b889f146205f60ea883c82bf008408b8783002208dc09e80d102a71e9c6c84117822e148408b803f02a6057c2d28f4b18fe38441f288cd11ba1f448db8c4323461a7c3788d41229a222c7258b0703e60a3a0afc89f236d054e0fd83cc828f104c5f640a98c8202a208bc3dd0042017c00886410fb202a68db8427035227bc10f8415207e166c25c82550a2e155202fc0210022017c34081c304660e2202fc05f008a1e54428879b01522f743d78b5b00421e0c02280110c82087c064800f0fce1c6c617819b172e1872064c59b09720b12054c851008a008413a80c880bf0084008805f0152045c52581470e3647620a3ca5d02be45ac7a78a36822f02a461b802100be3e4467c87a70cbe054c3c1874b0e92190410f851f0586066403f40a98042017c3c1872b0d520044270803f103e08dc09e80a914f62a7c5258a370de20c846bb8b7f1eb22c941db8901123203443d387a507921de42c68f2081a31e0c6a4874b18f625dc0cf8de481970c848888b6d0d460fdc08b81ac8153017c0108e89046d02466bf8a3c80bf00fc048805f1532322c5258f9714b9017e01f8c3700be2cfc54990e7148a295c1948445028d0246010803f015225d454c8a7b153e322c52590950d3e1bc460e86dd16561efc64a8815012225ec7bd85528123292c04888011ea628da054c021007e02a414f809081531f4402f80a90de225bc18888970b4a45343358b3f1c2246c478f83cf02863502054ca9321ce369c06540918c82104c04f89ed07c62b8c75b879716ce028400f852b0c35019e0ee88f8808711cc39d846e80430084008803f00ce011453d8a9f1522322c37e8043070223bc1cf83a3071a282452585f700a20fec32a859b0f121a5c49884910aaa13ec28e80d08087019c022803f15222a7c37e8c8b00861a5c59540438042019c548804301222974022803f153e1bf453d8c8b12ea004427081a1035e10b478981b314421a5c8a68ab902fa0e9c054893083671bf4641830d069d06be02286fd12ea138404b8d791d723c4c0c08a37092210ac18683cf144221fc0278d9f16f6282426485f707f601445c641a194ba011437e8975186e292c789832916fe025e16587690f49024652e8045007e2a7c37e8a7b191625d400884e1103602443da809714420c340c080dd085a11cc0d981ae83030fc4788847481bb0edc17180690139025e52e8697008a29ec6458975012e10b47898ab901ba05f60918f6681bb1a5c37e83a71262126c054c4a31456041204bc25f0f6a011437e8a7b1916206c3d3897509c21d741e783b710fe025c02781810922128c04e81831af2367c5658a37141217dc1fd80510caa166c054855509f6034628c84de812329740228975186e292c789832916fe32fc55c82e28087019c0228021008623bc1cf83a3071a104c504824f1495))) (q (q (ReplayFast.packedGroup 6 0x3a8481a8879000216dc0258e991386396c50d82131756071c0af404ba06a21e40008e5b0d2e07dc4e187e11d4216dc074821319961a5c0258159026903a67508c7f175622141db8b43160101e600780e9006640d4937896b037601e20e3c9951ed6041203cca25146e07dc5058dd5129231fc4428183080e023c6678827084e18943178079010e3aec03f41bb806628dc4b5903503ee463c5058dd512920f0c677842f15d6023c43541ad90120cc41b48553076a0f9465c88ff12b60fe2074c033000216dc0d680e88367041428388cb19d906b612c90b9206a3be44a285f3143103a612c8a37145e282c7f9908d1072167c121823f2062262c4128b0910760f1c43a4033801e1a5c552919f143e28d44b89035000224446e489c303ee06b40198a9d215a3ed459f8b751f1220e423c81bf0aca0582019c00f0e56287c8cf8dc90a821a5c0fb89c3146a16dc3f08c7f076a24843bb83ff060e23e401980e9026e09ca0d6c00f0d2e2a944e189712266053c41c883b1c5e06fc23e40ad801e02b20c5c76d1f5905fe0078a5b234e0c8c1f68c431a0e074c57582dd0ad623540c5415f82b61102074c065041e0c1c6a3834d08ea0c9c0ee889b01d1056e0c981950699017e0ca86b91bd20ae422040018002017c3ca87250d1a003c561874481c70f944d48b6f1ce901b62d3814680bf003c000805f145229c453c8ac314e9017e007800100be25845478a2d1516447c1cb8685104e18c43148633001a2e2c32d866921521cb455386a5025607dc5b78599118a1a8c759824c80bf0004342806d001a1ef41cb8c6d001e00342d38a9d02fe017a036c00f0d0a49bc1cb887900da2b0c75081ad153d01b6007868524de0e5c43c90ad153a2a94621806d05c102de7d3800c815b0c7c405400180021a3434b87270e4a038c39480ad1ece1bb434b8727101202da071c0010e4e1c9434680e31b4a003c2d086970e4e1d144048325064e0ce419d833702be1b9c37787db03661dcc35e8491072a1c8c2fb815b0c0906ce00786970e8a06cc35885c4836720a431988550d79057e0078339064e0c9434b87270e8a1aec0af88550ee61b4a0afc00f07621d12071c0e300021a346d2872681c7003c000868d0e4a1d1475080010e4a1a34393815f0dde003c3a2872707620c9c19288090fb61a3439388550b8a0c843cd88090e4e034c07187230bee01441e083ad02a2132408485e482bf1a34392800f0b4a1a5c0af874482d3220442d837905ca154a0afc49910163a841d8815e800300045388cab02d206cc00787e112b228a453c804b14bd06d6375880b1d3a0c9c0358105120e0fd42c78495099a139a025c6eb231e07dc75084d3026a16bc2d88b77101206bc44283b70d16040c205887b073a012a0d7c66d107a06ec6404169800229c46558a2902d206bc0d9c85914f506be0078a7909c21bac4ac8e5b1d4206bc404840b02b316bc2d88158835f003c53c8959026905a61cb8a2882b301ac08288f507ea12940b441358dd6463c0fb8ea110163a741b48321064e154c44285e5136a1e8c109839b19e1000642c8000822b18a4307833e800304d40ac8a91000204520bec173199e01e208ac00f19522a3c53189610b4a134c6d38369093a387408a817d072e33a4361417d9fbe06ba08ac5a5093a461c26983b1073a3b0c086849307ea11940828ce91fbd0006007813502b22a440be90350dce16842708a8f12c21f84000812d0bee01441e086050a0615dc2b984d917461314002833f0342186c2a8807914a5000600785a5151e27fc1ce8e6d0c9a2f0c08a86a10d46000208ac00f151e001452989ff1786169407185c30c52189432691111016290419283270e6611dc704865f147e04544ee820305e105f600784e1151e25842d283b102fa1a8435183970c9a33a403584f911ea129c2e2400199d200020bec5a506d2369c4b0817d0e5a06be2d2880b064e0c94888847d0f463d920bec00f0b4a2a3c4058327064a44441b4800514a60ec46d380e317663b0c3268f5d0c4a1ccc23b84791c1245347ef86e10cbe431c935823b134e28fc154825f0471056609a8159195206bc34b8ca910f205f42d28e9c835f003c87b8a6b16761a5c05b41ad8d2e396c0fb86c282b304d40d683970bee16840ac81af0dce40d402883c10c0a140c502857309b213145d185510d2a200c20181d70cf905660078895001e1a5c37590f7154a06b409a8499101607dc1b483210366097c0ac83c08367003c34b8971143e467c57b8564835b06b409a41af90f206ba0d6c00f035a2a944ba8a090dd60e740d741ad835a1bac1d888791d420b9a0d7c4990d2e05f675083b11306041424b817c835b003c4b88a0721ee1bac34b880b23c207dc5ea849b02861cb41e74135945a04d451b40758d7640c415d8074826b003c51a89490332369c3f48369110a1dcc09a889883530da4597419f8c32149c51f4115833e003c2c181a112822a5c14e8a0721ee3b148f08f4b1016038c74e8033094604540a484371e2506860078a8f033f0964560400180021cca05fc0bf147901b63aa8c3f00d905e63e0861d02f200520ccc5a51451060639c85090e79045e37b8a5e80bf017c08b8e9d02fb202c0afc32710aa0b220a3cb6d174e202a08bc8070c4e144c74e869b09f2082c1a440bf9426439405f8f88813b) (ReplayFast.packedGroup 6 0x1aa43f0817908062d541d88ac117561cb457586690a8604c43dd8e3315a62244149880d139e096c1c186f9166a232c46c88b704d207744ef413191ca04c47a585f9025a27520bcc7e112b229cc2018ac1175638cc6d3872d18fe150c046844111b2064c0c7834713be0c9419386f902d104c650088e505760bc2027c2ed0ef602c42ff8f03002a06ac0be80370fc204c410681d705c6369c39683af076a0edc487890710f6013c0da83110dee461c70e8e590b1e139c249872f08ca07d409081de809f0bb43bd85ff02fa1c4c027825702423e6410a404f89c2075c12f817f009e077c14f82151b3e14fc31c41318ef63c0c2ff80150cea05e2090c44f002a19d40f08121026105e65d5862502f105fe2d085e0827b0aac66d40b1816206ec1ad8a36816300dc05881e503ae051c109813c816333bc0588949145228940cc842f011e20945f58fb7035102c60028cef12a2293c32683131b4e209431986c305760adc2fc82f103621cb44ea4037806e07cc42780b103a60ce2058c1f30e4a00140d2403785da0b642db8037037625d451b8a6d08061bdc4138005158229742a181d315321e4418a87650882102c65d808f101202c4224403785da0b640bf81d3044e1c2c01b8a271fe62bf45174227836a093c57e81fa806f074c16c82890c7a16dc35487e1006e250411382f38df20aae37b8a10844f336c1558243047e056434f87bb110225bc23e40378b6e1aa43f080371b360ac466e82270dce495411d837b193e0fac28582ab90b60562144c63d0022074c155879d02e60a2430e8671157d0aae38a863d06ce27940bd82f283a70cf4385417f85da0b642db86a90fc205fc4a481e5144a33bc89e882518fe10bc2378543011e0aac236417f82fe0d3c395837c82ff06d40a3821302fe0c445f58c7f03a61bdc6d38bbd04d61a2a1becb3102b10d9e38a8c6e86b7001452e434f800a293406d8afd14a90d364068fad0209095e17f8256867718a45da833e866f192403f42ed90b2082c01980450e4a07cc3eb8337006601143eb81f30d1a1c94427800506760694000833d0cc62b04413862f00ba15120e6cc2b03e503a65d0800101d2113409081e120e60bb40e680830fee1a52074c7cf01d200543a4834d1c5634fa1a6c4dd0ab50d262d0871f00a2181414385731f7d0cf631e830e867700cc0f9884f067309c4412430f802205f4530830e866f1c843cd41b98372182a007c00f0bc50c8e0078886863f003c46d4313801e461201ec00f00790c4600787f4829f003c0a740ab801e02aa185c00f1ab101c600780708607003c8ab42ff801e185217cc00f10c50bbe007862085db003c56642e7801e2cea171c00f21ed0b8600788448597003c76d42c9801e245a14ec00f05390b1e007895e858b003c57a42c3801e49d2157c00f21590a7e0078ec48533003c6794297801e0c0a13ac00f0845095e007831284ab003c12b424f801e44ca123c00f108d08e60078fd2846f003c8ae421f801e42f210ec00f2211085e0078ca0842b003c8f04213801e469a108c00f2235083e00788e2841b003c4b8420b801e16020fdc00f152d07d60078a4883e7003c3a241e5801e28d20efc00f140d075e0078a7883ab003c54e41bb801e2a920dac00f14d506860078a8e82bf003c50f4147801e296a02ec773115900ce007803312c22a3c516815f15161a14798805d001a062c6608189070604ac45b911f15821a1c2d6914d0286202c1a281470e3240ac186815b83622bfa02ec00f00662a3c516815f151600145298f3112c200042db8a912152000c41c8a890cbe01747088ac10c4a1db40e38161088205e430e85271602056c0bd8ce70406130a0afc859006628b40af81a082c318f430c415f801e1cac0198a8f15221f845168961000216dc0accbab1582150c00288651b4e31fc39683e5076e237446f88e111621dd403288f9057618d40ee867310b904d641c895310450476204882505762bb206ac80b165618440a140798c8a1dfc043404b8a4a188a019c0010b6e00cc00687bd0dd6012c43c8079198204747508059158223243b8818901aa100c37582131b920b1c1a285e902861254533407980661ef434b800d0b5a02b2025c8590067003c00085b70066097c02580790d0a49bc43c811d00862a7a08ec6971d421d9c611833d16c220946f4820d032a265c4944079801e012c01980010b6e1bac34b887904c601e451b800515522b045d58a5d0ee2189408e817d0882004430e8cbb0f9e19c452581e5002904763758ac10ee21a5c131825f198201640c488c901a903a63e781e481ab1bac34b85ad1d3a202c190814309aa31d47ef824c80f31f8412f80438dd6270c72d869704c601dc72b8439011e13fc02140778dd61a5c0fb89c30b76023420388d907be209a025c00f0d2e1bac5528a3512e200cc12f89c303ee012c03b8a9d215a2cfc5ba8839037e10d406a816080ef003c3958a3512e21f8403b86970dd607dc4e18c7f00f101de00786970dd625c4192820d00ee144c1a28b170d76064423540798dd61a5c23e8c75136a0c8408e404b801e2a944b89133152e053c41c883b037e15b446e81f7079e2cd46c8824708f900ce03c8033206a00042db88791d42012c510869704263cdc5b0840317560b1c1a2815b0bd220242208a6d164a06d2025c03300f2)) (q (ReplayFast.packedGroup 6 0x28247ee86f709a6115451080491e4e13b40e9855f0aba39020c9c0010c7a48e4023867b0fc2064c22a8b95186e3e441bc80db1486350c5004193808e1aa417981839282060c0c3c42f0331060e50789f7149a31fc396804909a605866d3868a828312f403e8785018e00044eb82230d9d02c637c8a1a808f011c1068147037606841098697167e07546838c430162197c3d3824f015a075c171811c815b000431e81610a4e147c1a190170f0235ec04a4047815a25d452e8a910d2e1bac1f98b4d1bd246e47858be104c6011c6458a7b1f9618cc595805d020a24943088710808f02b454886eb0d2e098c52e83f317c20e648dc8b4d1bd225d402380590b5a2c94317892b10163f2c308810506620fd2023c0010b6e2974785875323722a7c34b82631bd218944ba8441247229840c1808f0326063c5808fdd1412109c0a0813b0602011c084818714da134c0248b77144208ec5a241878002032c2d085e9018e428475f87f304e902b605690ab167e42ac4b08a530172061c8bf4199967e2d3405c81879e160de408ccfb70a862392056c6970dd621e4131918f015a061c82c8119149d02b6375869704c621e40568187801e16ec05cc42f011d02b600085b70dd61a5c0fb918f04c621e472d80ad18fe0f3c2dd88f1080e209c31281931602063c91c89f702820e2c13582670d76478c05c411d90163f2c375869703ee0cc41b48ed117d605a413d81ac819700042f4899c815b0c7c4a88a5d14a61f840214035866a0002019c00d041500060e6800d0f7a00cc0f98199006600043ca80350d0a1bcc37a813f0e5100d601981cd0f7a08b40f980010f2a1e6c0068ac30d1a213c3eb86811e622b045d58cc10ea61db40c488bf006a1ca405686a31832080c10c83410d9502b60838b98806b00cc0e681f30f7a00045d5879515862b643464033845a1a040e687bd001a00cc01a820d03ae07d42d383211eb22c945bf80cb079d00ce1168681006607343de800d000200d410681d503ea0c8405685ad01d2053407781b5030e057a01ac11d039a1ef4201822d0d0200cc354800d0de2062c413862f1e622b0401a812b0312041c45981ef16da0d14124830d10e611d40d8902b03b9092638c85ee823b07343de8001045a2914190896908061a0401986a9001a209c205862d158204741f488e483a31ea43ab81d10f7e3254147422d90220732083c1070d0e063c095406f837e0834035812b09d224841f28c1d0ef201ba0e6c0010415072631f87850a3e17fc17b40c98c7e1e1406441318cbe013a08dc4431e7504663f481a8821f32b404440ef848a067440587b302320dba074c38f1c0901ce14d8642806b009c0148b87129900460088a610029003e3368443107900161248c9506de043c3ae4001801e1a04408800f006a1c9428d80350e4a07cc007868107261f6c000807302361c9c3eb81f30fc2001419d8131034901ce03987150ef627941b386cb01de08b482f4001806a1c9400783930fb6011434080010d1a0a1c3948aad006a003c340872507261f6c00082870bda07cc4278005034a07340744035801e160c1608a37001e1a041b087e1025a34a41d080350512289c26986f7035e0aac335872d039100d600783a11a5204b41608a370d020d843f08001145a00d41438a2709a606bc155866b231e0722143c5ed02fe1c7c143865306910b061cb800e855706bc206429f8ef61f3c40142938dee1772007c859001d02b600681fb0b5a1a7c05641e58f3a334c03f40d592ca290c532831b143100de17f8b5a801f00dc176800f03e61c9406a819998da1c9a06ac04505b2220c3944073823607ca033c69f0269003e01b82ed0d521f84007815900e603545d5862900ce29ea0acc1790375035635487e102b225d453684030b5a1bdc2698827104a18b43178b25175a19940cc83cf07ca02341db812b1256203467480d48333100c3c88fdf19d223920acc5b70d521f84033c0671b6e0562033c40319822eac560850b06c61cb44ca862d1162019c082400f806e0bb435484e105b2003c51b81e5145218a4331864d16b62fd4701843708720662007c2d9001e246c0dd400f85b20a4c10681d70cc62d6c6d3800f107210dc21c84d50daa0db41e7429398da0b6435487e112b205666c887bb02b10a2638985a10bee05fc1e08051075a15fc7958c2500fe078c53742699ec629ea12bc541080a239210ac6290b4e209c4118405080e1cb43338363038e0f942a085371156171a0f0c2ff06f207ea0e9c64b0092090c71b86e283571bdc52641999b4e1354160407380e628da0bcc8830369050e4418a4c8163084c5ad403785da02c401b81f30fae1c9402287210f36046c098c77b02fa17fc78183d7002a3aec3218010823709c4560404f90461cdc31289c4806f02c401b82ed0d52013c53d81bb12ea28dc2018c8b10562eac41286250c6604c454c869f0eca0a4c4068d412222229445f8913064a0c9c0a184d51c0617940de811b0cde0bc459586f9043104c63a986a90fc21cac2ff82f71e06239428f8527002a0aa47db867500fe109c27a8a3e809f02c401b804f129228a40f281990fd20da43968b2f0552101432188250eca3edc517830f1e3d013e01b82ed009e04c410681d703f6369c34f91111ece0c94193872d18fe05a42a9808d0df22dac46482908263) (ReplayFast.packedGroup 6 0x8147eb8657000200641c0820504be18f40f386ad0fc200641d1872d13ee003c21441e7800208142f4899d12fe094411080c7062e09fa0e6c3a102bd06f644b833f1106297a0d8c671059d06ae51083a51411061643c8cab00bd060e3898c8e82ef165c3e6880282bb0574000406580ca208a0aec0fb02ce366a0aac5a50351051e0008d6f06ee0cdc2eb412394421c3c53641198e0633f207fc16d19f903a659e897281b729ec0b68b7c813301fc321815506d501b691a800080cb18a46094047800240540bb807e8033011c0328019028e077c5f3881103e901a626a85530206318a032c0ff008e07540a3820d0032003403281b5102203a40fa40658002011c07f8019028e0754378820d001a138403681d7164a01940d082330246057a032c035164a16b434b86271f963d9c198806900ca0fc475c8185013101b600085f7008e064c102806d1e523b3c1018211058e12444fe406d8002081410b4047800203fc00c800d106a011c08c806d191605740238019106a322c06d80ff00da0c744a0800d0356062c5278a5f13f63c2c0e08b4d07e6134c61c8b25020e061470e860881b7000407f806d0232011c00c800d106a322c06d815d8c52170441184910ea61b3c11186c881b7011c07f806d112e0064006812d030e293c408818280db03fc08c80470032003441a80db0356322c44b815d0c52170c2e08f6306a2187c14b882301c2035c2488753057a0e0c0c48981115e01b4282905b079603120aec04701fe036c44b8019001a06ac2708a4f11a227ec1f9815d03823c2c5a6818b164a041c3178717054906ae52b8fed14e9036e00084e10232011c00c800d025a08cc40881ab1fda036a0d5c0ff0356011c4a88a4f1472283c37887e906a22ffc12282b5016704ac05941ab94ae1e3450d91bf1489060e52f80e91479046602380ff003200347ad8629149e29c48dc8a74808f03fc00c800d03560c740c18047134a062c4a081191c7a06c45a68f0b07e6181c083818513ea2e646d4914d164a1a8c23240e9865203a20d8c9f917ce28ea08cc9f7149a0f4451c40478002060c07f81ab063a011c00c800d131e1b4402b9105036216b408c8c3923ce0424484828c836306ac0c1910512a228e418d8a0e8357011c07f84bb08ae000431290151ade187a023c0ff1eb618940d58183039e06b44d291b90032003434b8046835b48e400041ab8032003407f8f5b0c5e18b431284e10196079c0c181cf035a06ac4d241ad80023d6c3128936835746e401a868510f2294c7e68697130a2d8413185b5103106665a980008327000407d8354830f25a419f8a748307204400c41439c8a075a08dc22f0e2a2b54587408b89a62c940454119825a0064006869f008e44142d684d3164a2eb4702829318723f7c33283310f4503fe42c801881b7284c51e917d237d02e6841800081170afc0e94061867e27ea023ca39149a16b41494019803206ec1098047167e0752023c047003206ec1098b5b0375011e00080190376084c0a3804700c2022c00081d70fc206ec1b080b902be1be41bc8beb18862d940fd87a7029a29f43a4851f001e01040da8311097e461c32585d1016a1e8a05cc001172a093c6214061800200640dd8213028e011c030808b842e2e541278f9080c300043f081bb08aa057c37c837917d62d940fd814d087a06d4188800f04c2192c0ef40198416000400c804700c229740458a4b186e0ca48c88a21172a0fa454c408b87e609a400083f312ea1f84354845514421be45a6862d0c5e3c2c13082d9141229b4024818300c623940958791062a0f92031c307057609ca030c019008e018403180b90fc21aa4395808a80c7018c030c061186e006402380db01720004354877b172a10f40cc894d12aa24cc4a240db80c228e407f80db164d03fe00080611472254461b8019008e1dec5ca843d141e0bcc526919106123bb4403880906560cb466b87c706c621c2030c00100c20064023845501fe02e621780b91e162d34333837902362fac7db854324d903fe00c895101b6295450780670df21d943b1908b038d01863f08019008e1aa4395806100c6022e21783f301723d8c7858b4d12b20462031c01912a208545274061808e1cac3f080190d52199c1b1872d076a248404581871e160184031877481171dec21e81428033082c0008047032600644ba8a5d14f6022c5258c37065246445108b9515321a7c19483f3011e350478583d30b52349440681f10e21022e1f98a7b12ea0d8407f8a990d3e322c7b38825065e27c440688c3122628ac26a8e030bca06f4337808b10362cac37286f90499060e2168fb281ff00041f98a7b12ea1f84354872b172a01046458a2105e629b44128b4d1872150c319810911ca3edc18382bb084e09b471d823b01fe282200cc70b0002006437b8183035623ec0d8418380321be43738047008203c49278a0e81e3389400040198002064c3f080470d52225c00c8b950082060c0968187181a41645278c7f0e5a1fa43358b2f01930ebc82185f88033064c02386a9035a46d46d387bb0d3e216c1bc866d079a453417283b500321fa447f88910a1a1cda020c0010b421c4c3bd80c91bf61e1c36584af00fe08a40788a6900820054175829e83632e9462141ada34629544b28198832700043f080470cf618f491c819314da)))) (q (q (ReplayFast.packedGroup 6 0x57c0078237061205c4667817d14fa0424740404789c2075c096800f07860d84171872d0d2e2d7c1b483b7079e3b44405887b009a012c023870701821e8a025c03503ae08340558bf50176126c081889303da09ba023c72d07ca237c4668361001e0f0c3128639061e06540c781fb049e11d47178b15135900860008019007e06ec07d802100ae17b4040803700020ea40b58150804300640dd800f00a2011c01b4019807e012c1a5802101b601dc5488a2114da29ec52587e90ffe006203bc0db007e012c1a58021155e1f8402d80ff104e208c15e812d023221e403b4119823229c207fc12d0c5218bc316895914e228f401683630706041421a8ab3116e20ec0ee89ae81b7000400780fb2472000431290150772103c426812e8103000431e92388043012c01f87e10042027c06d809f0241008600083a9007e012c1a5800f030a00840b68a7b191603fc2e08625061d008644b800f010218941878259104a008410b800107d616e414a820305720d7c0698eeb14ca3d2c1b4887681030864007404b807e1f84096804b010205fc3f0812080ef0d8c03b40818002051402585f701f6000400785d30c4a4054329864f0772103c14d83e108c202041f380a10afa00742944145809600fc3f0812d001e011c0bf8121a06a04b4039860f067e209c5ad8a71080a10e403b40738c5218b44ac8a1314e2375481b81c6808f00047948ecf059a1044023404b800200fc0078051009601cc46b8a2114f6292c3f4812102fa009431f86431efe314a090ca9104b22a6467e85b90d3203e47d5814480e7003c028805b801e016c41383b907d605f4039802480b740d443c800f0c4a0094866825921723f642dc8de90d721adc131863303121abc1028a42804b0094000404b801e014401f903510f207c45488a2114f6322c3f4805b0d2e3754035825b165623fc469822302fa0484338804a84472a446ea8697001e0f0c12c8a9919fa1ae48458f23040e33b20f8c00f03e2086641383b907d605f422780e883e340d443c800f0c4a0c3c12c8825032a008431881f1042742e45448405040907c681a90b910f2098c0f8420583ee273a012c17d004901ce03983e6830b000407d800f07523b3c4d183eb02e2164203bc4070b75014600080fb0be224dc2ea86490c8a12b403f916f044a05ec3a8403f807e01440dd8077000208140eb85a70cc608e203bc00100a206ec01f87a1006d0146000803f0fc204b4102805102fe000410287e1025a06f2028c001040a00fc3f0812d00a201dc0bfc975067e29ea028c0010e3e16842fb80510a0612441028b7d042901de00082050f42097c3f0812d10f20cfc5388a3d06c600b41c680768233169c109403f801e04640d081bb03c607ec01f800f03c6089a01fc1bb0782132401f41198002003c102817f03c606140b68a91023229b20c2cca90309085e5448a6318fe10142d28df510ed00864b98a710042017a0c2c001001e078c102825f0309078e000843f02fa190c012c0250022147c49f417f8002085c00783b300a21c7c2fb85a11b160f046a5850300fe13242448643043205fc68481e3147e423c1108151050a034c11d822318ea2a42111c00104b21c7c02885f70b42140c248820504462d3c10a4223a1721c7c02885f70b42140c24883c109921adc86386da8433000438f83b300a2352c6c5807f02fa078c0bf42178002003c102825f0f4232a410b80ff030b00d412c88250772065485c90db030a260c35c8263176216e440c8baf14c9085e000843f02fa29a40904171800205f40b841cf800208844ee4171854630ec7bf877f150103a6007817d07c6109c226883d002a197c02540878c4a021a032c0e912d1006625082450d2e372463a8f7b099a14c2007c019001e019440881c282c726240004065803205c40008065001e003400c822f131e073c08f81d70ac209542d380d302c5073e0008065131e08bc10b81cf0002003c006862900320e0441383eb08420d7a0e7d12b0031019600c806502e3003c4088aae80cb006410b811f001e003410c8171039e1d9c0a580648433216400742179022003a10ac6eb14e1084e2e0802b067d028e00080a31049003e007820a84230e8c03841e38c7e19c428b861a823b07d41c881de801f00641c0800f155e3f840f180b900320e3451c894d1482276c51e86970239078e00081c3040a2aba0a5c2050001047e1c681f4801f00640078125073e027c0e68001003204941c0821104261b9c17986f9055a48d47248a0f00fe03dc0f1814b023e35940c1421380320494108812d0fc2225c6d383a10e5a284c10a833f1422000438985a10bee39240209235236a01fc32f892e8423225c00c8da7074231fc3968a0f1426285c1f28f0b0fd2017204fc00101f63b3c79482cd20bd003e000836100320e0412f800f03760e8c0ef82050f4202e40eb81b5062206846548da7035e3d9434b8006801f00641c0800f013e3f5c10886eb01722ac2108c019070202e400c83a3112e27dc4ff89fb1376084204fc001001e097c3f08019070204b43d080b91952084c5488a6d191629ec26991870d2e2eb45958fdf013d084e396821314e2298c7a5821484271cb434b81f70426085663f8424842700b444b8a5f04231fa40f8cc7f0b75003e0008019040a115400781ef8dd62ac2007c0010032) (q (ReplayFast.packedGroup 6 0x6ec0a5812302a600f204fc0fb013e01f405d8170813f094480a817480cb198c1ba40338166019406a809f0066045407389591426061c4088a3d033a0c6c3d985b481cf00cc05980651f4d036653d800314e5027e0598065001e03ec2f6809f104618940ae85d9097a054204fc5ed01f6035405980650032027c4118aaf0c4a1764248882507d609ac10186bf1516339c5208ef1142d0356059806504be052c0ad816501b2056c0a58019001a039c06a8299112e09720b2c15b06c2039c408815b029602cc03280191f4e0a620adc0b300ca0a12073c00d01aa052c12f80b300ca006414c8897104a3c3c0ad80e717160b444c2840508d205943f8415b816600341a88065104a3c3c2d2800f07862e3c0738b8b01861a5c5b08ab91ece03be0f6820e81cf02cc03288251e1e16941b48e11080a2cba06ac0b300ca006454f8969104a0fac202840704c231fc2dd8a8a81670064143868480cb03bc06a8065112e08b42d6811502b61d5c3b6876f104e039c00c80ef00ca2abc06a822d02b6209c44b811504fe04b451e831b016508b606a80ef00ca225c006822d0ede09fc1188a4b04ba29ea118c8970032471413687e90cda1694118426d912e28f46e6819c845b006444b8aaf153e29d450d8a45204a439c3f48c7f0e5a119c597406581aa0194007826f0a5e00cc08a87570ede20440c386290b5a209c44b80e6830f04546b08a7a822b0064096818681ab03bc03280190492064c36881150eae035411482b0822b006450d8969148a0c6c53340ef80ca1d4c076c019001e00fc11c8091046608b40c286cf01a61244259915901da3e0c5a784f080cb0a244088289106a0a3408a8019025a2abc03281f90ece1dbc6738a41142e16b418d8bff048a03bc026826d065621f445e811883f3019410e872b1516286c52281f90ee61dc402c89b30d2e091449586e10ad213543e4803905ba0ba40c6818885130a3408a8019043a1d4c00792710512198c07d88390f4e278c686804702450a3600c800d01020a6493888970b4a3d2c3f48c7f04561dbc118ce11165d08ae54587731109045600c814b1aa208c4115800d0c52183c08a876704ba290208ac12d022908ae11880190296354409682c324e2225c21a838d011e20f4326822b10763edc08283830ad622dc2a742318032052c6a8821d0ea608c440882898032354409692710cc6302c08a4231801e0a24312863f0c862ee40a880d304610a260e78011033e113c15086170e9d0a1e18e823301610a16646826081631bc405840b3857a256453a8a3d1426101c3b680b317fd056e5578019025a18a4316862f1042256453a8a130ede0c341c188b702b5036641180190d0a18a4316862f12b229d451e8a7119560e345678263130a04ac107828301b100ce00c8032832319143248171017601fa073c12d0b860644035818911fe227417e80e684ff284c12e8a0c8033216400c407589aa00e201ac03500e900062e8800084f72fb4000427595060002139c9e7000109be511800084d72f4c000426989060002133cb9500010986739800082eb05d400042338466000212ac99d0001094616d8000849309840004239931e000211bcd6f000108c6474800082cf059c00040a7814e0002117c455000108b69158000825304a400042298f0e0002112cecf0001088e3d0800084430a340004095812a0002076c0ed0001086e4bf800081d700d4075421993ae000210bc3ab0001083e01a8818840b158400041dd887e00020dec7fd0001063e64b8000830b2c3c000417fa41600020b8d16f000105b6409800082d700d430141519efe00020a4cf81000105166e88000827b00d4199412393460002090cb9d000103f607e800081f703ec000411b86ae000208cc035043503fe1ae800081ef0d6400040e7806a039a06dc40f0001033e208800081930d4c00040bb84620002055c22900010246117800080ef0884000404b874e0002023c3a9000100fe1d98000806f1bac4e04019808e00fc0dd8179001e006401f80470376008401b4047800200fc0dd800f0032012c0af820d008e06d4113831b0392288c0fa404780421c2a01fc0010032012c3f0812d007e011c4ba8a2114da01dc19f8a7b04c2024203bc019009600fc023812314da28844ba807701230c6c52540778002020453d800f1446072454c8c03230e422c18a80ce808f00fc00c804b05e61c2c0008047007e00643f0812d04c206f2023c03f0032012c38580010102225c096800f14460724023883b231a1f4c3f483a108ce1f1c0aa4047827a0e8421c8437112e01b43f4804680db297c1dd90e51731012e08d8000807f00643f0812d032600fc025817e80af00043bd8f030f0e373a028c6f91425012e01f8019001e00840c987e1025a225c19f8090807f003c00c871300da00fc3218024808f3d2c0648154807f00043898e49246a3dfc03f817301ee059c38e4021800239245114019807e00640af81a1041e06ec01081d7008e0b9c02882ff16b6075c0da804b02bd01460eb81b505ce0684096836100a20d8c1778f4b16b6198c38384371b761e8a028c1d700970b8c5788eb900a1011e00c8021034200fc0e6815f0376083c02382ff107a198c0e6815f107a197c41d87a7008e16842fb892f00950146106800f0c4a00940fd8bdf01f20522025c00103ea) (ReplayFast.packedGroup 6 0x2c9402e83e4806b003c012c17d004a00d4321406580e6248a01ac0db18a5002e3f0800f00320014029812510f200ac03483bf001618943168065006a1dfc10b4069801e001401587e10032049443c805300d2208c4138753057a0fac203806b006a04bc80a406b8032010c032803f0a8214f48694069801e001401587e10032049443c80530c4a18b403285e904aa00d4151877f199e05443fc819680cb010c39681c7005a220c5314061856e0aec71d404380322884504808b14d900fe1b185ba806b17a42d0825513c61fcc502402b80f205f40a883e707c62b440b683730235002e002800f1046209c3a983eb1ede1184568816c800b003c1e18035001600340028259102200ac8928823032a18a4316895914ea29cc51e840504b6234c0e8402b90b2002a002c00b001a1cac00280118b4e18a400783c3104e1704203840500563d74411854100d60e0c47f88af1e6611ec0874005806a002c42c800d04be00644ac89fb14ea35445388cab0746062c6118acf0c5e098c095820f03da001427b400b806a097c0058259217200443f080d9000644944118acf080e1014318820f03da16e44054011801642e412c803504be00644128879077200fc0ca86290c62101403588ff0022084c02186b709361ae4475828103d6083a008cc8b00222a42021c00b04b200d4412825f10f200fc1dc86310086084a008c6b901de202a005c035003221e4005807104220a642d287e900c218a431880110586044c170895700ca20942028189020a01d42b84065803201c4938882118fe10d4418822a80c30a643f485a510f2208c413927107920af463f8b5f0d4a055472e822a8023003c0e7804b0c4a067c32f801117f6112c1298c84801700d443c872b04be003c3f0803f03c6006443c800f078616b43148f5d1ec601843f484050b82208c06b8541070e239403583830016387477d88ff115e02242b38064807f00644fd8a7b007e29c2032c50f018900d6032800d006a097c00c8859104618b4317806913fe2a2c15f81c111fa2c9493540698d2e0034411862f0c5a1ae413188b9041d019601a825f00ca42e4042804b00d2028c0014085a17216dc4118879104a06548498de904c61ae410781ed101616b402f406980ca42e401a800f009606f402680a304f10196105803504be00643f0803300d2070c411862d0c5e21e44128065080a2a4452581890d2e16b445f82fa80d3003c0ee80350096405441283eb01ee03f413a8ccf00fe12c428e898c80072a2c5488003151100f685c8a911512431c09a4035803200d43b6876f0ece27fc4b0803d001a16b415f8b2515622044520808502261b5c26a848b06560cb43a08553060a3ac201ec7e104b2003c9388d611816197c31e8011033e01dc261403584b21cac00c8035106a003442c8a0312d22a2c3b986970b5a202c59282bf07460164495861110222914089832b065a0dc43ea403584be006401a803c807f0e8c0214035807e096400c800f03ba00d41c08fd703860d841d18663055601343564035807e097c00c8879006a01945258a09185a044c2d686610cca122c2f2832b065a18da032c04300c900d601f836110f2096400781dd0e5616dc12f8019078601a45488a090b5a1dcc3b8869700b22c9415f880b1256030c308808f00ba062401a83e511e212942698fde80d3012c12f80431106298c026d01503cd00fe12c825f003200cc01eca8b24e208444b480428067078c0074019816600cc04980e700d200f40fa811f00320754106812d11fa00fc0af82c506362ffc3d9804d036900fe0348239003200cc04981d70b4e039c03481d5007e024411980d5030a06d40a280d303f60b2c12085c481cf00cc3a980d502be024c034803d03ea047c00c81d5041a04b418d819d036a1ed43d98bff009b064c02681d710f625ec1db40d581da01a6019803d0032047c06a815f01f6075462b82c50abe06840fa820d048a2c5c07389b316ee081c219832d00d1039e00c803303aa262c7dc853901cd03ee01980d502be006401e811f034207d40ea820d0ed21dac073843108661a5c1228c0716ee1ecc26a81a31365039e019801903aa0c34106800f078642040c6816a808f011c0ea40d5812600cc2d68019007a06840fa81d5041a1a5c07a880b06560cb40a581d712f602be2a987d481270064019803d03aa0034023c1bb05fe2cfa01ec033003200f402382c510220aba023c033008e08cc0da80931022220c0dd4093807a00cc023801903aa08cc0da88fd04be0d8400681bb035e0712023c0330032011c01981a1007a00640ea800d037602041718b5f1c2231fc1e78b3501260abc162409384be00f41b0803300320abc057889903d2093201ec0330032011c019803d0492075c007826f0032075400681bb0126057c7088f4b18fe0ed44838033001a14bc00c81d5001e0abc75981c90b1a138410f409380661d4c01e824903ae024410286cf01a60b8c5e8403d807a00cc00c8047902206ec3318322807b00cc00c821d007a075c0d081d5041a04b400681bb008e07340af830d1c220b8c7a58c7f079e0edc43f80931d72128435a804d05ad011e019800d0376006410e803d03ae06841b081d5041a097c1718f4b18fe38441e783b7166a024c75c86ab10160abc14880ae807b003c023803301f6089406780811022))) (q (q (ReplayFast.packedGroup 6 0x392c2b3856d119a237416f8d710e7e01bc2408037160d00460dd800f1ac207240084049801606ec0018049049e364400581bb0006010c0eb801903be01240fd837908721cb434f81f7011a232456988810ada2374264885b049e0d84106845f05c6089c12f8e2f0e2616840b481a701ae2f42024c1bb001e099c0128d9102f21e9c38985a100ad010e1058043001606ec00182d902f1010e0078003001606ec01282d9044d002e005820b00060e0400c80b90249008e011804314e5008e09c834d101a008a021c6291ec63e9c12b8e1e807f284c51e801913f633547c48c950dc61a841fb810b0dad00460a880108017002c105401187c60f840b98f748017000c00c800b0b6e2d54021803f0022282454c8c8b149600ec04e401180222d5402d8a4323623174089883b0faa1b64626403f8086002c00c8b550b6e000c0248a091532322c3f48b1d00c200fc56d805e80c3422c3c88a2107d609ea02fc00f0032282400181d9022203cc4a1846f1eca461c06983eb099229b4102816701fe1c4c2d081fd034e12bc0bd404996aa012402dcc270fd21a7c1bc81f7087200fa024c7e900322d5400186a914021cb46d385a50c9a0da40d483b7080a17e447688250ea6048450c806100c604dc09985c51eca135425340438086012438540438006099c00587e1001e009402186290e26319470f404980162d543f480490c523d8c7d3866706c6387c15e872d076e1504082404980061dec0078f0301d20fac0a88087104d00fe1db83e5101a208c412863112d900ee00c81d9086600ec23783eb01a609ca008c01914022f344fa400b80060064007800b002229ec4ac83bb21ca29cc093806d0e5a216c4408da718fe36448a68713014e08ec26485a1076a014c50984fd11fe040c2578b07016a0a2c05582008023003c001803300161f8400c805f00b60b6401f89411ed61cb466d80490f76004202fc00f000600cc00587e1003228245108a99163a0b6453684d31e4e074a02dc00f000600cc00587e100320b6401f800f07861cb466d804915a61a7c42d888106f21eec32f81f7047e15b402788cd11ba1d9426a828f160d0126532804909a606bc0b0403f940243644fc403d80fa02ec0a4403381221c54090894f0f3a03f40b840118e5a2244033400b8006002c3bd8019001e29ec4fd872d1b4e0044012400b80061dec13387e1001e10f401280430cce1cb40058011801e0f0c6c88b5b0e0e16b433187a7021a37b42fa400b8032220c4fc40058322175a001c003000a002c00881d50032077c0eb800d034200dc1068033164a0b4404b87b501b900de2d382088067003400c8adb03bd004642c800b800606ec00281d70032077c00581fb184e06845ef829d041a003c1e1814f049e216c0fb8ad306f22f342b681bf119a004407c8e2f09d20b7c25580e1135a2c1430085c28023000c002800b053a06ec0fb81fb184e2b4c1bc81bf011a23240a7856d11ba2f3442d824f0522050c22f400b800600640ef81a1000a075c1d1800b03aa06ec1068323055e1a5c3598b7503ee0c0c15980d103b603842ef813a8017000c00281d70342003c01286270b4e06ec1b1872b0d2e270c0fb83b5101623fc00783c316b602a4383400580060684002820b001a1a5c0ea801903be083440885ad057e07d440580f506560cb40574005800600140fd801903be002c1d18011102207d400181a10032077c10685ad0226122c19587d5065a0afc01b4011800606ec1278d908017000c002829d03f6068400783c3001a06ec1278b27107242344e1814f03ee0de40df80e4800b0014001885903761cac0d0801903be003c1e18697138607dc1b183e5075e2374005815f0b5a198c5ad89270e0e202c060813d10ba17d41038533058d002e42c80050376003c0ee901502b2198c8ee80ca80132b8c0d8861c800b003c019802a8007000c00680050012002c12c90b91022449441183eb0c5202fc0b682030d7206da005c0090006003400280190e56002c09288790022208c412862d0c5e18a453a89fb14e2284c20289851f72315c13b812b031216d427283e5113a0764075401180223542005c00f0006001400c800b104a0fac014820315a23a941f08b171482109c4ff8a17048a037a014c81102d9002e0028019024a21e40048003001a002c4ff8a171516339c0e0818b057e2c94758926b031245a412188bf023226c2005c005000600640928009001a20d43b3881103f1002642c8003800a002c12c90b90012000c8928823032a21e413186b71bd204ac08288f700521f447fc91b7007e239c21c84371612038c549402994422a7c20f8a988013002c12c800500b6002403288228013016c00590b904b2001400c800f078616dc01e8823104a1ae4316862f07d610141018029031203fc35b88f101a600fc5108a091532081c84585b30366449c00480c11f26129202dc00b21720964002801900be04944118825080a065443c805b14f6288450482351532322c318908b0b7e2cac095894307c9016e002805f03e2016a02fc00b217209642db8823104a21e402f8069a17209645488a89218e04c4569400b84161cac0028019001600d42d68069002225644fd8a711426396c03285ea80d300640028a7b14422a444ba8a09035618a45fa8bb90d2e128c24d80e101ae14c435c894b15b6) (ReplayFast.packedGroup 6 0xc0228d9100061a340228009005a1f143e380151046209c2038018802b0024005862f0c5a04ac00a40198012002c02e801598fe0f92003c003008a005400380250f5e31fc6d38019184e0f9200cc00300121c9c00c83b90012002c3188633025500660048003005a1a3200ac003000e1a34022801500561ebc8b28009000600bc13887af0d2e013a00ac003000e1a3402280250c7a00bc4f980030096079c7ea872880271fa40954007800601140d2842f16b6000c00387db034a003c34680450026006439340138006069417c80030012002c3778697008a260c81b8dd50c6604ac013866d0cd60f92003c003034a1a3434b801d0e4e001c7f1879a800f000c004801d000e008c0d2800f004e197c00f80550bfa31540258a610c32187429389150026430c01492690029007e001801f0e3e16840258a610c3218742938101002600a400a905d199e066c07b40298096072c45188ce804f000c68380448047002400187271fda0692003c003003a1c9c02281a50d1a1a5c2d2886d00061694096825f0d1a0d8411187290dda134c6d38d070cda000c3468697000e179200fc62505f1007600181a5008a10bc5ad8003034a003c02280199a0e197c91280ac801f000c4d5400b80061f5a004c1f30007000c004800b0de221640ea400b8012000c00588590161002e004800d0016000c048800f003a23442d386291ec60fac00c401d80060c7409f800a80332bec07f400f90b200260058003001e00240dd86f10df21bdc0ea815f036a099c05381e08013002400180b10016000c37380f10e15002600e800b0d52000c3f0802905e6014400485a70c52006400f85c3104e009c2038022803f3fbc001401980061b9c00c800f04521dec72481831e061b2c18c815100fe02ac0bb816f025200541f1844d077d0026014801d001200d4007800300a20bcc005882710460fac3a98183003e000c3738019001e034c08085c903fa364a004c00f00060bcc0058625004a002401b80ff02ce07f40b9817b0f3a060a01bc01900a6000c373800f02a200dc3c78f2b0156060c3418a3e8013006400781010012032401b4029803a002c00c8029007200ec2d38629007a170c069899104e500f600186e701e2002a01dc117000500e6014800b012200dc07f80d300723c6c005800f014e099c00e81268073002c0148267003a18a453d83bb1b2100a60058091003a000c3738019001e00a401c863f02e23e1c366403981220064007803901fe04040044039801e024400186e7019e2c4a014c00b003a00a400782670122000c37380190b4200dc07f86cd02022b8c1f187010142190c3ef857a806f000c373800f01b6033c0f2402980061b9c078401f82ce03fc0bd80bb0e3900760058003003a0c7409f80b0803b002c001800f00660b64179401b81fa1e7410c400b80061a1442c801f0006006c00582150cfe1a1400c801d128200a412c88250b4a3d2c1b486eb1512101443b402980322504001800f0e560094314833f1c3e3d8c7d380370a821ac415e88e4803b1c14001401b80061bac0d0400b80061a1442c800b0036000c00790350096002c12c882507d603dc07e817f00ee02540fe89b9003a1bac034401f800600640f7401b80061bac849400b8e16000c34290351952003c0ee804b0099000e00d803d03aa00640ef80030746002c00681d70b4e083456d8b25102207d40898f650dae122c26a8f7b065602f41fc875d0db9000e00d8029003e0c2c005881103ea00640ef820d001a000c2d68113033a30e40af813f0369007e001800f005200cc01c8151097a006c005881103ea057c00c805303be00342d681131b1e17940da84c90e26167200dc00f0016003400d801f007a204400c803f07d6000c139810107ce0a2c06981c312823d744fd8a3d14ea29cc8728f6b080a00ec3ab8180807f209c4868824803f006c007800b001a000c00c8859003e070c01f827301a604041f18427193a155c44b8f5d13f628f453a8b2d1ed600ec0c58fe90496029201fc00b10b2006400f81c30006006c006800f07d605447b18827104a14bc3c2895913f628f453a862f0ede0624083803f012206643678a5f22b212cc01d8a771f0602d200fc8110015006e007800b0052204400c800d0006010c139803901fa024409f804708a6114464e86770092007c00d84db05ea0f9c03f84bd0b2600045818848809303f40b18095003a3ada023c029007a003c0058811000600640218039027e011c00681c31ed62504048827301fa0f841f181ff02ae16b449a82bf21763a0c33081c102560f9416a804924aa01fc25e80010ea623f2024ccc702c5011e00c8a0114062e6c4fc404387d60544412864f0ea605d201ec859001500e600780030016204400c83bf007a0034139816d01fa02ac01c81fd09c6033201cc00d07c20f8c15380cd01360072014c00b0006006400788590022204413980fd028208846f3807f01760a6c01e82d304fa00a2008c151019e0502005c00b0022011c00c800b03be010c0eb8011023a07d40dd820d0006003c17f872d179a2acc01d883b16ca0f3c1f281fb0f4e0534133808313c6057c11e919106121344403832d0072042466b826508ee39a2008c00b0032077c02181d70376000c354800f07861cb402481d5055e0c8c1818427002207ec16582c90d3e)) (q (ReplayFast.packedGroup 5 0x1e6c3a9800d0fb60e24368830d048a378c365400d8012000c00d8753000e1c9c04886cf092200545be800c801700040018009000e1c9c00587e5016e001400187af0f52006450a400b8006002427080070e4e007c00a800d0c52208c0018009000a1f6c37a8019071200543b6876f000e31c4006879b00263bb4002830d00060024005800500321e6c21880070e4e18a43f787e9001d004e3a987a70e92141400980030012002c0028015001a00641c480070e4e005c00e875c8027000c0058009000a1ecc3b6876f0032001c393879b00260a0a00fc0090006006c003872703321d4c008c0b70029001e00080030036001c00887db027e2072008c003000a1ebc00c91310f35001e0008003000a006c00c879b000e1f6c40b86f507120c3412280110da2088403d80fd1bc605c2008c01b097608dc56b400780060004003801b0032024411c801f034a0044139811b01fa08840a08de700fe09f48798162803f3c2c00440078006000400d80190ea6007c40b8007013e004436883bf04422794094401f80061d4c00d80190f3608e40cc87230e52005400685ad1d95006e00080030012001434682470ece003400d8fa70e4d007600486290b4e06e482d401b8002000c00d881d00020014001800900161a343b380190f36006c3d787a9190617a4123800d0b5a1a5c342821b018e0aa4405898700b2230200dc0010006006c34686970d0a00643cd801d0fb6007c101816d02a2036c067864f018e06b45198728803f002400287670d7100760008003048e00342d680190f36052c3918113003a30e4394401d8002000c00d82470bd2086c063829b01b60f6a00dc0030012001434691b90349006640880158002082a007c12b054a16ac2ac860a800f000c0008009097617a43f282370436031a002c00100061e52000c859000601140038001000a003c39386631392000c00a8ed90e51005613387130b42054c02b400f80060004022800f005e3642007c003000a001c00080450cc6303c26e9015078a09a2002c003034a000401880448003000c0038045001e00943d7802f0d3e00140008729045e0d943ed400580062852000c003000e003c0028025008a00bc0538021000219740a883e302e604040c7807e80031684389878f0c7e12e40c18001034e342451f40058006003c00380330fb6005400c87af0d3e294438984bb0036001200cc025001f000c02281a5244a000c0d28019001e001c3bd80450e9229f4385851f0082456468382370002026200cc003008a069462180158006011400387a7005e1dec1338749087a1f6c28f8729028e1bec26984910102312c3914007800e) (ReplayFast.packedGroup 0 0x180090002001c008872680030004002800300161ca4379801b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466176 : (runProg 6 (evenMask 217) (s2466176,get4 s2466176 0) p2466176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h58 h59 h61 h112 h122 h123 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2904,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4027,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1493 32),Z2278⟩,⟨⟨(R u7 Z285 7),Z3372,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4136,Z999,Z999⟩,(R u1 Z1653 1),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,Z1163,Z1850,Z2660⟩,⟨⟨(R Z632 u69 69),Z3943,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1375,(R u71 Z2004 71),Z2783⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3178,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z4047,Z873,Z873⟩,(R Z1530 u96 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1707,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z506,Z3817,Z506,Z506⟩,(R u57 Z1220 57),Z1889,Z2693⟩,⟨⟨(R u70 Z673 70),Z3965,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1393 32),(R u112 Z2054 112),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R u123 Z3242 123) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z4070,Z903,Z903⟩,Z1549,(R u112 Z2358 112)⟩,⟨⟨(R u1 Z382 1),Z3495,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1089 70),Z1742,Z2579⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3903,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1277,(R u6 Z1924 6),Z2729⟩,⟨⟨(R Z709 u143 143),Z3983,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1427 u96 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2820⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 (R u112 Z3307 112) 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,Z4104,Z952,Z952⟩,(R Z1585 u96 96),(R u43 Z2393 43)⟩,⟨⟨Z434,Z3559,Z434,Z434⟩,(R u7 Z1124 7),Z1799,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3925,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u7 Z1971 7),Z2760⟩,⟨⟨(R u112 Z772 112),Z4007,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2928 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z4031,Z850,Z850⟩,Z1499,Z2287⟩,⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4148,Z1003,Z1003⟩,(R u65 Z1670 65),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z474,Z3742,Z474,Z474⟩,Z1176,Z1866,Z2664⟩,⟨⟨(R u6 Z642 6),Z3947,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1380 32),Z2017,Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z4052,Z880,Z880⟩,(R u32 Z1535 32),Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1057,Z1718,Z2541⟩,⟨⟨(R Z525 u107 107),Z3823,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 Z1229 57),(R Z1900 u69 69),(R Z2698 u115 115)⟩,⟨⟨Z682,Z3971,Z682,Z682⟩,Z1404,(R u57 Z2072 57),(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z161,(R u128 Z3246 128),Z161,Z161⟩,⟨(R u51 Z913 51),Z4075,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1560,Z2362⟩,⟨⟨(R Z391 u137 137),Z3505,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1097 70),Z1746,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z569,Z3907,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3987,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2830⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z958,Z4110,Z958,Z958⟩,(R u32 Z1598 32),Z2398⟩,⟨⟨Z443,Z3611,Z443,Z443⟩,(R u7 Z1130 7),(R (R Z1821 u44 44) u164 164),(R u51 Z2648 51)⟩,⟨⟨Z607,Z3931,Z607,Z607⟩,Z1339,(R u7 Z1977 7),Z2765⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2260 112),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 (R u121 Z3038 121) 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z4036,Z858,Z858⟩,Z1513,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4152,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u43 Z481 43),Z3749,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1190,(R Z1876 u5 5),Z2684⟩,⟨⟨(R u6 Z650 6),Z3951,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,Z2038,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3200 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z4059,Z889,Z889⟩,(R u32 Z1539 32),Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1067 6),Z1724,Z2553⟩,⟨⟨Z530,Z3868,Z530,Z530⟩,(R u57 Z1235 57),(R u6 Z1909 6),Z2706⟩,⟨⟨(R u7 Z694 7),Z3975,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R u57 (R u43 Z2080 43) 57),(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z187,(R u128 Z3292 128),Z187,Z187⟩,⟨Z926,Z4081,Z926,Z926⟩,Z1575,(R u112 Z2367 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3522,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1103 70),(R u51 Z1752 51),(R Z2593 u122 122)⟩,⟨⟨Z577,Z3911,Z577,Z577⟩,Z1307,(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3993,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1449 u157 157),(R Z2165 u105 105),Z2840⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3323,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),Z4116,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u112 Z2410 112)⟩,⟨⟨Z453,Z3635,Z453,Z453⟩,(R u71 Z1146 71),Z1828,(R u51 Z2652 51)⟩,⟨⟨Z613,Z3935,Z613,Z613⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1991 71),Z2770⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1484 32),Z2264,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u123 Z3085 123) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z4043,Z868,Z868⟩,Z1525,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3412,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4161,Z1037,Z1037⟩,Z1699,(R u57 Z2493 57)⟩,⟨⟨(R u43 Z493 43),Z3810,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1210 u96 96),Z1881,Z2688⟩,⟨⟨(R u70 Z664 70),Z3957,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u112 Z2045 112),Z2797⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4063,Z897,Z897⟩,(R u32 Z1544 32),(R Z2353 u48 48)⟩,⟨⟨(R u1 Z373 1),Z3475,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),Z1731,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z539,Z3899,Z539,Z539⟩,Z1271,(R u6 Z1918 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),Z3979,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2122,Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 (R u112 Z3298 112) 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u115 115),Z4087,(R Z948 u115 115),(R Z948 u115 115)⟩,(R Z1581 u96 96),Z2372⟩,⟨⟨Z427,Z3550,Z427,Z427⟩,(R u7 Z1116 7),Z1773,(R u51 Z2613 51)⟩,⟨⟨Z590,Z3917,Z590,Z590⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1962 7),Z2756⟩,⟨⟨(R u32 Z745 32),Z4001,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1453 u61 61) u157 157),(R Z2169 u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3328,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4121,Z990,Z990⟩,(R u1 Z1644 1),(R u112 Z2418 112)⟩,⟨⟨Z460,Z3663,Z460,Z460⟩,(R u71 Z1153 71),Z1846,(R u51 Z2656 51)⟩,⟨⟨Z622,Z3939,Z622,Z622⟩,Z1365,(R u71 Z1999 71),Z2778⟩,⟨⟨(R u1 Z811 1),Z4020,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R u112 Z2268 112),(R u128 Z2896 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2908,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z4028,Z845,Z845⟩,(R u32 Z1494 32),Z2280⟩,⟨⟨(R u7 Z286 7),Z3373,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4137,Z1000,Z1000⟩,(R u1 Z1655 1),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z471,Z3690,Z471,Z471⟩,(R u32 Z1168 32),Z1851,Z2661⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,(R u32 Z1376 32),Z2005,Z2784⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z35,Z35⟩,⟨Z875,Z4048,Z875,Z875⟩,(R Z1531 u96 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨Z1048,Z4166,Z1048,Z1048⟩,Z1710,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z512,Z3818,Z512,Z512⟩,(R u57 Z1223 57),Z1890,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3966,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1394 32),Z2060,Z2804⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R u123 Z3243 123) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z905 51),Z4072,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1550,(R u112 Z2359 112)⟩,⟨⟨(R u1 Z383 1),Z3498,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1091 70),Z1743,Z2580⟩,⟨⟨Z558,Z3904,Z558,Z558⟩,Z1286,(R u6 Z1925 6),Z2730⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u128 (R Z3312 u96 96) 128),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z953,Z4106,Z953,Z953⟩,(R u32 Z1589 32),(R u43 Z2394 43)⟩,⟨⟨Z437,Z3560,Z437,Z437⟩,(R u7 Z1126 7),Z1800,(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3926,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1333,(R u7 Z1973 7),Z2761⟩,⟨⟨(R u112 Z778 112),Z4008,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,Z4032,Z852,Z852⟩,Z1500,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4149,Z1004,Z1004⟩,(R u65 Z1673 65),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z477,Z3743,Z477,Z477⟩,(R u32 Z1178 32),Z1869,Z2665⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1381 32),Z2023,Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z4054,Z882,Z882⟩,(R u32 Z1536 32),Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1060 6),Z1720,Z2547⟩,⟨⟨(R Z526 u107 107),Z3824,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1231 57),(R Z1901 u69 69),Z2700⟩,⟨⟨Z686,Z3972,Z686,Z686⟩,Z1405,(R u57 Z2074 57),Z2808⟩⟩,⟨⟨⟨Z162,(R u128 Z3247 128),Z162,Z162⟩,⟨(R u51 Z916 51),Z4076,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1571,Z2363⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1099 70),(R u43 Z1748 43),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z574,Z3908,Z574,Z574⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3988,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1434,Z2158,Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z963,Z4111,Z963,Z963⟩,(R u32 Z1601 32),(R u43 Z2399 43)⟩,⟨⟨Z446,Z3613,Z446,Z446⟩,(R u71 Z1139 71),(R (R Z1823 u44 44) u164 164),(R u51 Z2649 51)⟩,⟨⟨Z609,Z3932,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),Z2766⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u112 Z2261 112),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 (R (R Z3050 u107 107) u115 115) 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z4037,Z860,Z860⟩,Z1514,Z2304⟩,⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4158,Z1032,Z1032⟩,Z1695,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u43 Z484 43),Z3750,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1193,(R Z1878 u5 5),Z2685⟩,⟨⟨(R u6 Z651 6),Z3952,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1386 32),(R u112 Z2039 112),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z4060,Z892,Z892⟩,(R u32 Z1540 32),Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1069 6),Z1725,Z2557⟩,⟨⟨Z532,Z3895,Z532,Z532⟩,Z1237,(R u6 Z1912 6),Z2707⟩,⟨⟨(R u7 Z695 7),Z3976,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u57 Z2081 57),(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z188,(R u128 (R u112 Z3293 112) 128),Z188,Z188⟩,⟨Z929,Z4083,Z929,Z929⟩,Z1576,(R u112 Z2368 112)⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,Z1105,(R u51 (R u43 Z1754 43) 51),(R u51 Z2600 51)⟩,⟨⟨Z578,Z3912,Z578,Z578⟩,Z1312,(R u70 Z1951 70),Z2753⟩,⟨⟨(R u71 Z732 71),Z3994,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2166 u105 105) u122 122),Z2841⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3325,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),Z4118,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u112 Z2411 112)⟩,⟨⟨Z454,Z3639,Z454,Z454⟩,(R u71 Z1148 71),Z1837,(R u51 Z2653 51)⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,(R u123 Z1355 123),(R u71 Z1993 71),Z2771⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1485 32),Z2265,(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3095 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z4044,Z870,Z870⟩,Z1526,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4162,Z1039,Z1039⟩,Z1701,(R u57 Z2496 57)⟩,⟨⟨Z495,Z3811,Z495,Z495⟩,(R Z1213 u96 96),Z1883,Z2689⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u112 Z2048 112),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z4065,Z898,Z898⟩,Z1545,(R Z2355 u48 48)⟩,⟨⟨(R u1 Z376 1),Z3488,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1076 6),Z1733,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3900,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1272,(R u6 Z1920 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u7 Z703 7),Z3980,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u96 96),Z2124,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 Z3301 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u115 115),Z4088,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1582 u96 96),Z2374⟩,⟨⟨Z428,Z3553,Z428,Z428⟩,(R u7 Z1118 7),(R (R Z1796 u107 107) u115 115),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z592,Z3918,Z592,Z592⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1965 7),Z2757⟩,⟨⟨(R u32 Z751 32),Z4002,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1457,(R u43 Z2181 43),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z4122,Z992,Z992⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨Z463,Z3665,Z463,Z463⟩,(R u71 Z1155 71),Z1847,(R u51 Z2657 51)⟩,⟨⟨Z625,Z3940,Z625,Z625⟩,(R u123 Z1366 123),(R u71 Z2000 71),Z2780⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,Z2269,(R u128 Z2900 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2926 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4029,Z847,Z847⟩,(R u32 Z1496 32),Z2283⟩,⟨⟨(R u7 Z287 7),Z3375,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4138,Z1001,Z1001⟩,(R u1 Z1656 1),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z472,Z3691,Z472,Z472⟩,(R u32 Z1172 32),Z1852,Z2662⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,Z2011,Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z4049,Z876,Z876⟩,(R Z1533 u96 96),Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,(R u57 Z2505 57)⟩,⟨⟨(R Z522 u107 107),Z3820,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1225 57),Z1892,(R Z2695 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3969,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R u57 (R u43 Z2067 43) 57),Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R u123 Z3244 123) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z907 51),Z4073,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1552,Z2360⟩,⟨⟨(R u1 Z385 1),Z3500,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1093 70),Z1744,Z2583⟩,⟨⟨Z564,Z3905,Z564,Z564⟩,(R (R Z1291 u58 58) u154 154),(R Z1926 u166 166),Z2736⟩,⟨⟨(R u71 Z717 71),Z3985,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1429,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3317,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4108,Z954,Z954⟩,(R u32 Z1590 32),(R u43 Z2395 43)⟩,⟨⟨Z440,Z3602,Z440,Z440⟩,(R u7 Z1127 7),Z1812,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R Z604 u5 5),Z3929,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1334,(R u7 Z1974 7),Z2762⟩,⟨⟨(R Z786 u96 96),Z4009,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1478 u125 125),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 (R u121 Z3026 121) 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z4033,Z854,Z854⟩,Z1506,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4150,Z1019,Z1019⟩,(R u65 Z1679 65),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u43 Z478 43),Z3745,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u32 Z1181 32),(R Z1874 u5 5),Z2666⟩,⟨⟨(R u6 Z647 6),Z3949,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1382 32),(R Z2033 u48 48),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3198 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z4056,Z884,Z884⟩,(R u32 Z1537 32),Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1063 6),Z1721,Z2548⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,(R u57 Z1232 57),(R Z1904 u69 69),Z2703⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u57 (R u43 Z2076 43) 57),Z2809⟩⟩,⟨⟨⟨Z163,(R u123 Z3256 123),Z163,Z163⟩,⟨Z919,Z4078,Z919,Z919⟩,Z1572,Z2365⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),(R u51 Z1749 51),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3909,Z575,Z575⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3991,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1439,Z2161,Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z4112,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u43 Z2401 43)⟩,⟨⟨Z450,Z3632,Z450,Z450⟩,(R u71 Z1142 71),(R (R Z1824 u44 44) u164 164),(R u51 Z2650 51)⟩,⟨⟨Z610,Z3933,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R Z1979 u167 167),Z2767⟩,⟨⟨(R u1 Z800 1),Z4013,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1482 32),(R u112 Z2262 112),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3052,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4039,Z863,Z863⟩,Z1516,Z2311⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4159,Z1034,Z1034⟩,Z1696,(R u112 Z2483 112)⟩,⟨⟨(R u43 Z487 43),Z3756,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1196,Z1879,Z2686⟩,⟨⟨(R u6 Z653 6),Z3955,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1387 32),(R u112 Z2042 112),Z2794⟩⟩,⟨⟨⟨Z88,Z3211,Z88,Z88⟩,⟨Z894,Z4061,Z894,Z894⟩,(R u32 Z1541 32),(R Z2351 u48 48)⟩,⟨⟨Z368,Z3471,Z368,Z368⟩,(R u6 Z1071 6),Z1727,Z2560⟩,⟨⟨Z535,Z3896,Z535,Z535⟩,Z1269,(R u6 Z1914 6),Z2712⟩,⟨⟨(R u7 Z697 7),Z3977,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u57 Z2083 57),(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z189,(R u128 Z3295 128),Z189,Z189⟩,⟨Z935,Z4085,Z935,Z935⟩,Z1578,(R u112 Z2369 112)⟩,⟨⟨Z424,Z3545,Z424,Z424⟩,Z1110,(R u51 (R u43 Z1760 43) 51),(R u51 Z2606 51)⟩,⟨⟨Z579,Z3915,Z579,Z579⟩,(R Z1316 u89 89),Z1952,Z2754⟩,⟨⟨Z735,Z3997,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2167 u105 105) u122 122),Z2846⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3326,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4119,Z981,Z981⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u112 Z2412 112)⟩,⟨⟨Z457,Z3641,Z457,Z457⟩,(R u71 Z1150 71),Z1839,(R u51 Z2654 51)⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,(R u123 Z1357 123),(R u71 Z1994 71),Z2776⟩,⟨⟨(R u1 Z808 1),Z4017,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1486,(R u112 Z2266 112),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3097 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z4045,Z871,Z871⟩,(R Z1528 u96 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4163,Z1041,Z1041⟩,Z1704,(R u57 Z2497 57)⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,(R Z1214 u96 96),Z1884,Z2690⟩,⟨⟨(R u70 Z668 70),Z3961,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,Z2049,Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z4066,Z900,Z900⟩,Z1546,(R u112 Z2356 112)⟩,⟨⟨(R u1 Z377 1),Z3489,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1077 6),Z1736,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3901,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1274,(R u6 Z1921 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u7 Z704 7),Z3981,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u96 96),Z2126,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 (R u112 Z3302 112) 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u115 115),Z4089,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1583 u96 96),Z2380⟩,⟨⟨Z431,Z3555,Z431,Z431⟩,(R u7 Z1120 7),(R (R Z1797 u107 107) u115 115),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z596,Z3921,Z596,Z596⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1967 7),Z2758⟩,⟨⟨(R Z761 u48 48),Z4005,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1462,(R u43 Z2185 43),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4133,Z995,Z995⟩,(R u1 Z1649 1),Z2424⟩,⟨⟨Z466,Z3668,Z466,Z466⟩,(R u71 Z1156 71),Z1848,Z2658⟩,⟨⟨(R Z627 u69 69),Z3941,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 Z1368 123),(R u71 Z2002 71),Z2781⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R Z2273 u107 107),(R u128 Z2902 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2927 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z4030,Z849,Z849⟩,(R u32 Z1497 32),Z2285⟩,⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4139,Z1002,Z1002⟩,(R Z1661 u161 161),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z473,Z3696,Z473,Z473⟩,(R u32 Z1174 32),Z1860,Z2663⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,Z2014,Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z4051,Z878,Z878⟩,Z1534,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1053 u69 69),Z1716,(R u57 Z2506 57)⟩,⟨⟨(R Z524 u107 107),Z3821,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1226 57),Z1895,(R Z2697 u115 115)⟩,⟨⟨(R u70 Z679 70),Z3970,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1403,(R u57 Z2070 57),Z2806⟩⟩,⟨⟨⟨Z141,(R u128 Z3245 128),Z141,Z141⟩,⟨(R u51 Z911 51),Z4074,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1553,Z2361⟩,⟨⟨(R u1 Z386 1),Z3501,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1095 70),Z1745,Z2586⟩,⟨⟨Z565,Z3906,Z565,Z565⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),Z2742⟩,⟨⟨(R u71 Z720 71),Z3986,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R Z2142 u58 58) u170 170),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3318,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z4109,Z957,Z957⟩,(R u32 Z1595 32),Z2396⟩,⟨⟨Z442,Z3603,Z442,Z442⟩,(R u7 Z1129 7),(R (R Z1820 u44 44) u164 164),Z2647⟩,⟨⟨(R Z605 u5 5),Z3930,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1336,(R u7 Z1976 7),Z2764⟩,⟨⟨Z792,Z4010,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z4034,Z856,Z856⟩,Z1512,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z480,Z3746,Z480,Z480⟩,Z1186,(R Z1875 u5 5),Z2667⟩,⟨⟨(R u6 Z648 6),Z3950,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R Z2035 u48 48),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3199 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z4058,Z886,Z886⟩,(R u32 Z1538 32),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1065 6),Z1722,Z2551⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,(R u57 Z1234 57),Z1905,Z2704⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,(R u57 (R u43 Z2078 43) 57),Z2810⟩⟩,⟨⟨⟨Z164,Z3257,Z164,Z164⟩,⟨Z925,Z4079,Z925,Z925⟩,Z1573,(R u112 Z2366 112)⟩,⟨⟨(R u65 Z405 65),Z3521,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1102 70),(R u43 Z1751 43),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z576,Z3910,Z576,Z576⟩,Z1306,(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3992,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1440,(R (R Z2164 u105 105) u122 122),Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3322,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),Z4114,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R Z2406 u48 48)⟩,⟨⟨Z451,Z3633,Z451,Z451⟩,(R u71 Z1144 71),(R (R Z1825 u44 44) u164 164),(R u51 Z2651 51)⟩,⟨⟨Z612,Z3934,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1988 71),Z2768⟩,⟨⟨(R u1 Z802 1),Z4014,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1483 32),Z2263,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u123 Z3083 123) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z4041,Z866,Z866⟩,Z1517,Z2317⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4160,Z1035,Z1035⟩,Z1698,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u43 Z490 43),Z3757,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1202,Z1880,Z2687⟩,⟨⟨(R u70 Z661 70),Z3956,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1388 32),Z2043,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3231,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z4062,Z896,Z896⟩,(R u32 Z1543 32),(R Z2352 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1073 6),Z1730,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z538,Z3897,Z538,Z538⟩,Z1270,(R u6 Z1915 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z3978,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2117,Z2814⟩⟩,⟨⟨⟨Z190,(R u128 (R u112 Z3296 112) 128),Z190,Z190⟩,⟨(R Z947 u115 115),Z4086,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1579,(R u112 Z2371 112)⟩,⟨⟨Z425,Z3546,Z425,Z425⟩,(R u7 Z1113 7),(R u51 (R u43 Z1763 43) 51),(R u51 Z2610 51)⟩,⟨⟨Z580,Z3916,Z580,Z580⟩,(R (R Z1317 u89 89) u122 122),Z1958,Z2755⟩,⟨⟨Z739,Z3998,Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),Z2847⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3327,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4120,Z986,Z986⟩,Z1640,(R u112 Z2416 112)⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,(R u71 Z1152 71),Z1841,(R u51 Z2655 51)⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,(R u123 Z1358 123),(R u71 Z1997 71),Z2777⟩,⟨⟨(R u1 Z809 1),Z4018,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,(R u112 Z2267 112),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z4046,Z872,Z872⟩,(R Z1529 u96 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4164,Z1043,Z1043⟩,Z1705,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,(R Z1215 u96 96),Z1886,Z2692⟩,⟨⟨(R u70 Z670 70),Z3962,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1392 32),(R u112 Z2051 112),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z902 51),Z4068,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1547,(R u112 Z2357 112)⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),Z1741,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3902,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1275,(R u6 Z1923 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z706 7),Z3982,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u96 96),Z2135,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u128 (R u112 Z3304 112) 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4102,Z951,Z951⟩,(R Z1584 u96 96),Z2382⟩,⟨⟨Z433,Z3557,Z433,Z433⟩,(R u7 Z1122 7),(R (R Z1798 u107 107) u115 115),(R (R u51 Z2617 51) u179 179)⟩,⟨⟨Z599,Z3922,Z599,Z599⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2759⟩,⟨⟨(R u112 Z769 112),Z4006,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1468,(R u43 Z2188 43),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3353,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4135,Z998,Z998⟩,(R u1 Z1650 1),(R Z2434 u107 107)⟩,⟨⟨Z468,Z3670,Z468,Z468⟩,Z1158,Z1849,Z2659⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1369 u89 89),(R u71 Z2003 71),Z2782⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1492 32),Z2276,(R u128 Z2903 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466176 ok2466176)
